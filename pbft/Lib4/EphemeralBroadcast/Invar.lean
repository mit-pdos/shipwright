import Lib4.EphemeralBroadcast.Defs
import Framework.Std.Lemmas
import Framework.Link.AbstractProof

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralBroadcastRestriction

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
    AbstractEphemeralBroadcast.seqHonest nodes = Dafny.Seq.gen nodes.length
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
      AbstractEphemeralBroadcast.seqHonest nodes := by
  unfold AbstractEphemeralBroadcast.seqHonest EnumeratedNetwork.honestNodes
  simp only [Dafny.Seq.map_isSome_eq_gen]
  exact gen_congr_getElem! _ _ (fun x => x.isSome) (fun x => x.isSome)
    (AbstractProtocol3.nodes1_spec nodes).symm
    (fun i _ => by rw [getElem!_nodes1]; simp)

theorem seqHonest_nodes2 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) :
    AbstractEphemeralVote.seqHonest (AbstractProtocol3.nodes2 nodes) =
      AbstractEphemeralBroadcast.seqHonest nodes := by
  unfold AbstractEphemeralVote.seqHonest AbstractEphemeralBroadcast.seqHonest
      EnumeratedNetwork.honestNodes
  simp only [Dafny.Seq.map_isSome_eq_gen]
  exact gen_congr_getElem! _ _ (fun x => x.isSome) (fun x => x.isSome)
    (AbstractProtocol3.nodes2_spec nodes).symm
    (fun i _ => by rw [getElem!_nodes2]; simp)

theorem seqHonest_nodes3 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) :
    AbstractEphemeralVote.seqHonest (AbstractProtocol3.nodes3 nodes) =
      AbstractEphemeralBroadcast.seqHonest nodes := by
  unfold AbstractEphemeralVote.seqHonest AbstractEphemeralBroadcast.seqHonest
      EnumeratedNetwork.honestNodes
  simp only [Dafny.Seq.map_isSome_eq_gen]
  exact gen_congr_getElem! _ _ (fun x => x.isSome) (fun x => x.isSome)
    (AbstractProtocol3.nodes3_spec nodes).symm
    (fun i _ => by rw [getElem!_nodes3]; simp)

theorem seqHonest_semiInterpretNodes {Message ExtraState1 Node1 Node2 : Type}
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2) (codec : Codec.Bytes Message)
    (st : ProofBuilder.AbstractState ExtraState1 Node1) :
    AbstractEphemeralBroadcast.seqHonest
      (ProofBuilder.semiInterpretNodes refn codec st) =
      AbstractEphemeralBroadcast.seqHonest st.nodes := by
  unfold AbstractEphemeralBroadcast.seqHonest EnumeratedNetwork.honestNodes
  simp only [Dafny.Seq.map_isSome_eq_gen]
  exact gen_congr_getElem! _ _ (fun x => x.isSome) (fun x => x.isSome)
    (ProofBuilder.semiInterpretNodes_spec refn codec st)
    (fun i _ => by rw [getElem!_semiInterpretNodes]; simp)

theorem nodesSends_nodes2 (nodes : List (Option Node)) :
    AbstractEphemeralVote.nodesSends (AbstractProtocol3.nodes2 nodes) =
      nodesPrepareSends nodes := by
  unfold AbstractEphemeralVote.nodesSends nodesPrepareSends
  refine gen_congr_getElem! _ _
    (fun x => if x.isSome then x.get!.send else none)
    (fun x => match x with | some n => n.p.send | none => none)
    (AbstractProtocol3.nodes2_spec nodes).symm (fun i _ => ?_)
  rw [getElem!_nodes2]; cases nodes[i]! <;> rfl

theorem nodesSends_nodes3 (nodes : List (Option Node)) :
    AbstractEphemeralVote.nodesSends (AbstractProtocol3.nodes3 nodes) =
      nodesCommitSends nodes := by
  unfold AbstractEphemeralVote.nodesSends nodesCommitSends
  refine gen_congr_getElem! _ _
    (fun x => if x.isSome then x.get!.send else none)
    (fun x => match x with | some n => n.c.send | none => none)
    (AbstractProtocol3.nodes3_spec nodes).symm (fun i _ => ?_)
  rw [getElem!_nodes3]; cases nodes[i]! <;> rfl

theorem computeSend_nodes2 (nodes : List (Option Node)) :
    AbstractEphemeralVote.computeSend (AbstractProtocol3.nodes2 nodes) =
      computePrepareSend nodes := by
  unfold computePrepareSend
  simp only [AbstractEphemeralVote.computeSend_eq]
  simp only [seqHonest_nodes2, nodesSends_nodes2,
    ← AbstractProtocol3.nodes2_spec, getElem!_nodes2]
  generalize SeqUtil.find _ = k
  cases nodes[k]! <;> simp

theorem computeSend_nodes3 (nodes : List (Option Node)) :
    AbstractEphemeralVote.computeSend (AbstractProtocol3.nodes3 nodes) =
      computeCommitSend nodes := by
  unfold computeCommitSend
  simp only [AbstractEphemeralVote.computeSend_eq]
  simp only [seqHonest_nodes3, nodesSends_nodes3,
    ← AbstractProtocol3.nodes3_spec, getElem!_nodes3]
  generalize SeqUtil.find _ = k
  cases nodes[k]! with
  | none => simp
  | some n => cases hs : n.c.send <;> simp [hs]

theorem getElem!_interpretNodes {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : State P1 P2 P3) (i : Nat) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]! =
      (st.nodes[i]!).map interpretNodeHelper := by
  rw [getElem!_semiInterpretNodes]; rfl

theorem nodesCommitSends_interpret {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3) :
    AbstractEphemeralBroadcast.nodesCommitSends
        (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      nodesCommitSends st.nodes := by
  unfold AbstractEphemeralBroadcast.nodesCommitSends nodesCommitSends
  refine gen_congr_getElem! _ _
    (fun (x : Option AbstractEphemeralBroadcast.Node) =>
        if x.isSome then x.get!.cvote else none)
    (fun (x : Option Node) => match x with | some n => n.c.send | none => none)
    (ProofBuilder.semiInterpretNodes_spec _ _ _) (fun i _ => ?_)
  rw [getElem!_interpretNodes]
  cases st.nodes[i]! <;> simp [interpretNodeHelper]

theorem computeCommitSend_interpret {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3) :
    AbstractEphemeralBroadcast.computeCommitSend
        (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      computeCommitSend st.nodes := by
  rw [AbstractEphemeralBroadcast.computeCommitSend_eq]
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
      cases hs : n.c.send <;> simp
  · simp [hk]

theorem computePrepareSend_isSome_node (nodes : List (Option Node))
    (h : (computePrepareSend nodes).isSome) :
    ∃ k, k < nodes.length ∧ nodes[k]!.isSome ∧
      nodes[k]!.get!.p.send = computePrepareSend nodes := by
  unfold computePrepareSend at h ⊢
  dsimp only at h ⊢
  generalize SeqUtil.find _ = k at h ⊢
  by_cases hk : k < nodes.length ∧ nodes[k]!.isSome
  · exact ⟨k, hk.1, hk.2, (ite_eq_left hk).symm⟩
  · rw [ite_eq_right hk] at h; exact absurd h (by simp)

theorem computeCommitSend_isSome_node (nodes : List (Option Node))
    (h : (computeCommitSend nodes).isSome) :
    ∃ k, k < nodes.length ∧ nodes[k]!.isSome ∧
      nodes[k]!.get!.c.send = computeCommitSend nodes := by
  unfold computeCommitSend at h ⊢
  dsimp only at h ⊢
  generalize SeqUtil.find _ = k at h ⊢
  by_cases hk : k < nodes.length ∧ nodes[k]!.isSome ∧
      nodes[k]!.get!.c.send.isSome
  · refine ⟨k, hk.1, hk.2.1, ?_⟩
    rw [ite_eq_left hk]
    exact (Option.some_get! _ hk.2.2).symm
  · rw [ite_eq_right hk] at h; exact absurd h (by simp)

theorem next_global {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (h : tr.base = .global g) :
    (next pcall crypto codec ctx0 st tr qy).nodes = st.nodes ∧
    (next pcall crypto codec ctx0 st tr qy).extra = st.extra := by
  unfold next
  rw [h]
  cases g <;> by_cases hc : TickOk st <;> simp [hc]

theorem next_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (h : tr.base = .local_ d c l) :
    next pcall crypto codec ctx0 st tr qy =
      { st with extra := nextExtra crypto codec ctx0 pcall st tr qy
                  (nextNodes crypto codec ctx0 pcall st tr qy),
                nodes := nextNodes crypto codec ctx0 pcall st tr qy } := by
  unfold next
  rw [h]
  simp

theorem nextExtra_noop {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (nodes' : List (Option Node))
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

theorem nextNodes_noop {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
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

theorem nextNodes_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    nextNodes crypto codec ctx0 pcall st tr qy = st.nodes.set d (some ⟨
        AbstractPreprepare.nextNodeLocal crypto codec pcall.pp st.extra.pp
          (decide (LeaderOkC st)) (leader st) st.time
          (transition1 crypto codec tr ctx0 qy) st.nodes[d]!.get!.pp,
        AbstractEphemeralVote.nextNodeLocal pcall.p crypto
          (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes)
            st.extra.p st.nodes.length
          st.time (transition2 crypto codec tr ctx0 qy) st.nodes[d]!.get!.p,
        AbstractEphemeralVote.nextNodeLocal pcall.c crypto
          (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes)
            st.extra.c st.nodes.length
          st.time (transition3 crypto codec tr ctx0 qy)
            st.nodes[d]!.get!.c⟩) := by
  unfold nextNodes
  rw [h]
  exact ite_eq_left hd

theorem nextNodes_length {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) :
    (nextNodes crypto codec ctx0 pcall st tr qy).length = st.nodes.length := by
  unfold nextNodes
  split
  · split <;> simp
  · rfl

theorem nextNodes_getElem!_ne {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (i : Nat)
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

theorem nextNodes_isSome {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (i : Nat) :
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
    (ex : AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (newsend delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) :
    (AbstractPreprepare.nextExtra ex stable time delay newsend
      delivered' deadline
      interrupt retiring leaderRetiring).params = ex.params := by
  unfold AbstractPreprepare.nextExtra
  dsimp only
  split_ifs <;> rfl

theorem leader_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) :
    (next pcall crypto codec ctx0 st tr qy).extra.pp.params =
      st.extra.pp.params ∧
    (next pcall crypto codec ctx0 st tr qy).extra.p.params = st.extra.p.params ∧
    (next pcall crypto codec ctx0 st tr qy).extra.c.params = st.extra.c.params ∧
    (next pcall crypto codec ctx0 st tr qy).nodes.length = st.nodes.length ∧
    leader (next pcall crypto codec ctx0 st tr qy) = leader st := by
  have key : (next pcall crypto codec ctx0 st tr qy).extra.pp.params =
      st.extra.pp.params ∧
      (next pcall crypto codec ctx0 st tr qy).extra.p.params =
        st.extra.p.params ∧
      (next pcall crypto codec ctx0 st tr qy).extra.c.params =
        st.extra.c.params ∧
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
        · exact ⟨preprepare_nextExtra_params .., rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
  refine ⟨key.1, key.2.1, key.2.2.1, key.2.2.2, ?_⟩
  unfold leader
  rw [key.1, key.2.2.2]

theorem next_nodes_extra {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) :
    (next pcall crypto codec ctx0 st tr qy).nodes =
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

theorem seqHonest_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) :
    AbstractEphemeralBroadcast.seqHonest
      (next pcall crypto codec ctx0 st tr qy).nodes =
      AbstractEphemeralBroadcast.seqHonest st.nodes := by
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1]
  unfold AbstractEphemeralBroadcast.seqHonest EnumeratedNetwork.honestNodes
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
      ∃ q, qy = some q ∧ qok st d (EnumeratedNetwork.transitionEvent crypto base) q) ∧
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
  let honest := Partition.count (AbstractEphemeralBroadcast.seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesSendsBy f nodes))
  if id < nodes.length ∧ nodes[id]!.isSome then f nodes[id]!.get! else none

theorem computePrepareSend_by (nodes : List (Option Node)) :
    computePrepareSend nodes = computeSendBy (·.p.send) nodes := rfl

theorem computeCommitSend_by_at (nodes : List (Option Node)) (k : Nat) :
    (if k < nodes.length ∧ nodes[k]!.isSome ∧ nodes[k]!.get!.c.send.isSome then
      some nodes[k]!.get!.c.send.get! else none) =
    (if k < nodes.length ∧
        nodes[k]!.isSome then nodes[k]!.get!.c.send else none) := by
  by_cases h1 : k < nodes.length ∧ nodes[k]!.isSome
  · obtain ⟨ha, hb⟩ := h1
    simp only [ha, hb, true_and, and_self, ↓reduceIte]
    cases h : nodes[k]!.get!.c.send <;> simp
  · rw [ite_eq_right (fun h => absurd ⟨h.1, h.2.1⟩ h1), ite_eq_right h1]

theorem computeCommitSend_by (nodes : List (Option Node)) :
    computeCommitSend nodes = computeSendBy (·.c.send) nodes :=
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
      (AbstractEphemeralBroadcast.seqHonest nodes) = true := by
  rw [Partition.sub_iff]
  refine ⟨by simp [SpecLibrary.seqMatch, nodesSendsBy,
              AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes],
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
      (Partition.count (AbstractEphemeralBroadcast.seqHonest nodes))
      (nodesSendsBy f nodes))[j]!) (h3 : (nodesSendsBy f nodes)[j]!.isSome) :
    computeSendBy f nodes = (nodesSendsBy f nodes)[j]! := by
  set hpart := AbstractEphemeralBroadcast.seqHonest nodes with hhpart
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
  have hhon : AbstractEphemeralBroadcast.seqHonest nodes' =
      AbstractEphemeralBroadcast.seqHonest nodes := by
    apply List.ext_getElem
    · simp [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes, h1]
    · intro i hi hi'
      have hil : i < nodes.length := by
        simpa [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes]
          using hi'
      have := h2 i hil
      rw [getElem!_pos nodes' i (by omega), getElem!_pos nodes i hil] at this
      simpa [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes]
          using this
  have hpers : ∀ i, i < nodes.length → (nodesSendsBy f nodes)[i]!.isSome →
      (nodesSendsBy f nodes')[i]! = (nodesSendsBy f nodes)[i]! := by
    intro i hi hs
    rw [nodesSendsBy_at f nodes i hi] at hs ⊢
    rw [nodesSendsBy_at f nodes' i (by omega), h2 i hi]
    by_cases hn : nodes[i]!.isSome
    · simp only [hn, ↓reduceIte] at hs ⊢; exact h3 i hi hn hs
    · simp only [hn, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hs
  set honest :=
      Partition.count (AbstractEphemeralBroadcast.seqHonest nodes) with hhonest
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
        (Partition.count (AbstractEphemeralBroadcast.seqHonest nodes'))
          sends')[id]! = true := by
      rw [hhon, ← hhonest]
      exact honestMajorities_pack _ _ id (by omega)
          (by rw [hsid', hsid]; exact hc) hmaj'
    have := sends_unique_by f nodes' id (by rw [h1]; exact hidl) hm'
        (by rw [hsid', hsid]; exact hc)
    rw [this, hsid', hsid]
  · simp at hc

theorem vote_nextNodeLocal_send {Private Message Nonce : Type}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
 (h : node.send.isSome) :
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
      tr node).send = node.send := by
  have hns : ¬ AbstractEphemeralVote.InterruptSendOk node tr := by
    unfold AbstractEphemeralVote.InterruptSendOk
    split
    · rintro ⟨-, h2, -⟩
      cases hs : node.send <;> simp_all
    · exact id
  rw [AbstractEphemeralVote.nextNodeLocal]
  unfold AbstractEphemeralVote.nextNodeActive
  by_cases hret : AbstractEphemeralVote.Retiring time tr
  · simp only [hret, ↓reduceIte]
  simp only [hret, hns, ↓reduceIte]
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, _ | _ | ⟨cr, src, lmsg, ps⟩⟩ <;>
    simp only [EnumeratedNetwork.transitionEvent,
                        apply_ite AbstractEphemeralVote.Node.send, ite_self]
  all_goals generalize ctx.interrupt () = ctrl
  all_goals cases ctrl <;> simp only [ite_self]

theorem nextNodes_getElem! {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (i : Nat) :
    (nextNodes crypto codec ctx0 pcall st tr qy)[i]! = st.nodes[i]! ∨
    ∃ c l, tr.base = .local_ i c l ∧ i < st.nodes.length ∧ st.nodes[i]!.isSome ∧
      (nextNodes crypto codec ctx0 pcall st tr qy)[i]! = some ⟨
        AbstractPreprepare.nextNodeLocal crypto codec pcall.pp st.extra.pp
          (decide (LeaderOkC st)) (leader st) st.time
          (transition1 crypto codec tr ctx0 qy) st.nodes[i]!.get!.pp,
        AbstractEphemeralVote.nextNodeLocal pcall.p crypto
          (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes)
            st.extra.p st.nodes.length
          st.time (transition2 crypto codec tr ctx0 qy) st.nodes[i]!.get!.p,
        AbstractEphemeralVote.nextNodeLocal pcall.c crypto
          (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes)
            st.extra.c st.nodes.length
          st.time (transition3 crypto codec tr ctx0 qy)
            st.nodes[i]!.get!.c⟩ := by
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

theorem computePrepareSend_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (hk : ∀ i : Nat, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.p.send.isSome →
      (nextNodes crypto codec ctx0 pcall st tr qy)[i]!.get!.p.send =
        st.nodes[i]!.get!.p.send) (h : (computePrepareSend st.nodes).isSome) :
    computePrepareSend (next pcall crypto codec ctx0 st tr qy).nodes =
      computePrepareSend st.nodes := by
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
    computePrepareSend_by, computePrepareSend_by]
  rw [computePrepareSend_by] at h
  exact computeSendBy_monotone _ _ _
    (nextNodes_length pcall crypto codec ctx0 st tr qy)
    (fun i _ => nextNodes_isSome pcall crypto codec ctx0 st tr qy i)
    (fun i hi hn hs => hk i hi hn hs) h

theorem computeCommitSend_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (hk : ∀ i : Nat, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.c.send.isSome →
      (nextNodes crypto codec ctx0 pcall st tr qy)[i]!.get!.c.send =
        st.nodes[i]!.get!.c.send) (h : (computeCommitSend st.nodes).isSome) :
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
    (priv : AbstractPreprepare.PrivateCall Private)
    (ex : AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : AbstractPreprepare.Transition Private Nonce)
    (node : AbstractPreprepare.Node) (h : node.recv.isSome)
    (hr : ¬ AbstractPreprepare.Retiring time tr) :
    AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok leader time
      tr node = node := by
  unfold AbstractPreprepare.nextNodeLocal
  unfold AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte]
  refine ite_eq_right fun hm => ?_
  unfold AbstractPreprepare.MessageTransitionOk at hm
  split at hm
  · unfold AbstractPreprepare.AcceptMessage at hm
    dsimp only at hm
    split at hm
    · obtain ⟨-, -, -, -, h5, -⟩ := hm
      cases hr : node.recv <;> simp_all
    · exact hm
  · exact hm

theorem vote_nextExtra_deadline {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractEphemeralVote.ExtraState Private)
    (perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring : Bool)
    (tr : AbstractEphemeralVote.ExtraTransition Private)
    (hr : retiring = false ∨ ex.deadline = none) (h :
      (AbstractEphemeralVote.nextExtra certx stable time delay ex
      perturb send send' delivered' retiring tr).deadline.isSome) :
    send'.isSome := by
  unfold AbstractEphemeralVote.nextExtra at h
  rcases hr with hr | hr
  · simp only [hr] at h
    split_ifs at h <;> simp_all [Option.isSome_iff_ne_none]
  · split_ifs at h <;> simp_all [Option.isSome_iff_ne_none]

theorem transition1_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    transition1 crypto codec tr ctx0 (some q) = AbstractNetwork.Transition.mk
      (AbstractProtocol3.lockstep1 codec
        (.local_ d (EphemeralBroadcastImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l)) tr.abs.pp := by
  simp only [transition1, hb]

theorem transition2_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    transition2 crypto codec tr ctx0 (some q) = AbstractNetwork.Transition.mk
      (AbstractProtocol3.lockstep2 codec
        (.local_ d (EphemeralBroadcastImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l)) tr.abs.p := by
  simp only [transition2, hb]

theorem transition3_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    transition3 crypto codec tr ctx0 (some q) = AbstractNetwork.Transition.mk
      (AbstractProtocol3.lockstep3 codec
        (.local_ d (EphemeralBroadcastImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l)) tr.abs.c := by
  simp only [transition3, hb]

theorem lockstep1_local {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3) (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∃ l', AbstractProtocol3.lockstep1 codec (.local_ d ctx l) =
      .local_ d ctx.pp l' ∧ (l' = l ∨ l' = .interrupt) := by
  unfold AbstractProtocol3.lockstep1
  cases l with
  | message => dsimp only; split_ifs <;> exact ⟨_, rfl, by simp⟩
  | _ => exact ⟨_, rfl, Or.inl rfl⟩

theorem lockstep2_local {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3) (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∃ l', AbstractProtocol3.lockstep2 codec (.local_ d ctx l) =
      .local_ d ctx.p l' ∧ (l' = l ∨ l' = .interrupt) := by
  unfold AbstractProtocol3.lockstep2
  cases l with
  | message => dsimp only; split_ifs <;> exact ⟨_, rfl, by simp⟩
  | _ => exact ⟨_, rfl, Or.inl rfl⟩

theorem lockstep3_local {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3) (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∃ l', AbstractProtocol3.lockstep3 codec (.local_ d ctx l) =
      .local_ d ctx.c l' ∧ (l' = l ∨ l' = .interrupt) := by
  unfold AbstractProtocol3.lockstep3
  cases l with
  | message => dsimp only; split_ifs <;> exact ⟨_, rfl, by simp⟩
  | _ => exact ⟨_, rfl, Or.inl rfl⟩

def RetiringStep {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l => ctx.retire () = true ∧
      (match l with | .timeout t => t ≤ st.time | _ => True)
  | .global _ => False

theorem transition1_retiring {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (st : State P1 P2 P3) (hb : tr.base = .local_ d c l) :
    AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) ↔ RetiringStep st tr := by
  rw [transition1_local crypto codec tr ctx0 q d c l hb]
  unfold AbstractPreprepare.Retiring AbstractProtocol3.lockstep1
  simp only [RetiringStep, hb]
  cases l with
  | message => dsimp only; split_ifs <;> rfl
  | _ => rfl

theorem transition2_retiring {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (st : State P1 P2 P3) (hb : tr.base = .local_ d c l) :
    AbstractEphemeralVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) ↔ RetiringStep st tr := by
  rw [transition2_local crypto codec tr ctx0 q d c l hb]
  unfold AbstractEphemeralVote.Retiring AbstractProtocol3.lockstep2
  simp only [RetiringStep, hb]
  cases l with
  | message => dsimp only; split_ifs <;> rfl
  | _ => rfl

theorem transition3_retiring {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (st : State P1 P2 P3) (hb : tr.base = .local_ d c l) :
    AbstractEphemeralVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) ↔ RetiringStep st tr := by
  rw [transition3_local crypto codec tr ctx0 q d c l hb]
  unfold AbstractEphemeralVote.Retiring AbstractProtocol3.lockstep3
  simp only [RetiringStep, hb]
  cases l with
  | message => dsimp only; split_ifs <;> rfl
  | _ => rfl

theorem transition1_retireOk {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (node : AbstractPreprepare.Node) (hb : tr.base = .local_ d c l) :
    AbstractPreprepare.RetireOk node
      (transition1 crypto codec tr ctx0 (some q)) ↔
      (node.retired = true → c.retire () = true) := by
  rw [transition1_local crypto codec tr ctx0 q d c l hb]
  unfold AbstractPreprepare.RetireOk AbstractProtocol3.lockstep1
  cases l with
  | message => dsimp only; split_ifs <;> rfl
  | _ => rfl

theorem transition2_retireOk {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (node : AbstractEphemeralVote.Node) (hb : tr.base = .local_ d c l) :
    AbstractEphemeralVote.RetireOk node
      (transition2 crypto codec tr ctx0 (some q)) ↔
      (node.retired = true → c.retire () = true) := by
  rw [transition2_local crypto codec tr ctx0 q d c l hb]
  unfold AbstractEphemeralVote.RetireOk AbstractProtocol3.lockstep2
  cases l with
  | message => dsimp only; split_ifs <;> rfl
  | _ => rfl

theorem transition3_retireOk {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (node : AbstractEphemeralVote.Node) (hb : tr.base = .local_ d c l) :
    AbstractEphemeralVote.RetireOk node
      (transition3 crypto codec tr ctx0 (some q)) ↔
      (node.retired = true → c.retire () = true) := by
  rw [transition3_local crypto codec tr ctx0 q d c l hb]
  unfold AbstractEphemeralVote.RetireOk AbstractProtocol3.lockstep3
  cases l with
  | message => dsimp only; split_ifs <;> rfl
  | _ => rfl

theorem pNodeAt_local {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (d : Nat)
    (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    pNodeAt st tr = st.nodes[d]!.get!.p := by
  unfold pNodeAt; rw [hb]; exact ite_eq_left hd

theorem cNodeAt_local {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (d : Nat)
    (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    cNodeAt st tr = st.nodes[d]!.get!.c := by
  unfold cNodeAt; rw [hb]; exact ite_eq_left hd

theorem latchStep_local {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (d : Nat)
    (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hl : LatchStep st tr)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hr : RetiredAt st.nodes[d]!.get!) : c.retire () = true := by
  unfold LatchStep at hl; rw [hb] at hl; exact hl ⟨hd.1, hd.2, hr⟩

theorem latchStep_children {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context)
    (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hl : LatchStep st tr) (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    AbstractPreprepare.RetireOk st.nodes[d]!.get!.pp
      (transition1 crypto codec tr ctx0 (some q)) ∧
    AbstractEphemeralVote.RetireOk st.nodes[d]!.get!.p
      (transition2 crypto codec tr ctx0 (some q)) ∧
    AbstractEphemeralVote.RetireOk st.nodes[d]!.get!.c
      (transition3 crypto codec tr ctx0 (some q)) := by
  refine
    ⟨(transition1_retireOk crypto codec tr ctx0 q d c l _ hb).2 fun h => ?_,
    (transition2_retireOk crypto codec tr ctx0 q d c l _ hb).2 fun h => ?_,
    (transition3_retireOk crypto codec tr ctx0 q d c l _ hb).2 fun h => ?_⟩ <;>
    exact latchStep_local st tr d c l hl hb hd
      (by unfold RetiredAt; simp only [h, true_or, or_true])

theorem vote_nextNodeActive_retiring {Private Message Nonce : Type}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (hr : AbstractEphemeralVote.Retiring time tr) :
    AbstractEphemeralVote.nextNodeActive vv crypto codec send ex size time
      tr node =
      { node with vproof := none, recv := none, retired := node.retired ||
                   node.send.isSome } := by
  unfold AbstractEphemeralVote.nextNodeActive
  exact ite_eq_left hr

theorem vote_nextNodeActive_retired {Private Message Nonce : Type}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr) :
    (AbstractEphemeralVote.nextNodeActive vv crypto codec send ex size time tr
      node).retired = node.retired := by
  unfold AbstractEphemeralVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, _ | _ | ⟨cr, src, lmsg, ps⟩⟩ <;>
    simp only [EnumeratedNetwork.transitionEvent,
                        apply_ite AbstractEphemeralVote.Node.retired, ite_self]
  all_goals generalize ctx.interrupt () = ctrl
  all_goals cases ctrl <;> simp only [ite_self]

theorem preprepare_nextNodeLocal_retiring {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : AbstractPreprepare.PrivateCall Private)
    (ex : AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : AbstractPreprepare.Transition Private Nonce)
    (node : AbstractPreprepare.Node)
    (d : Nat) (c : PreprepareAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hr : AbstractPreprepare.Retiring time tr) :
    AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok
      leader time tr node =
      { recv := none, retired := node.retired ||
          (decide (d = leader) && ex.send.isSome) } := by
  unfold AbstractPreprepare.nextNodeLocal
  unfold AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte, hb]

theorem preprepare_nextNodeLocal_retired {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : AbstractPreprepare.PrivateCall Private)
    (ex : AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : AbstractPreprepare.Transition Private Nonce)
    (node : AbstractPreprepare.Node)
    (hr : ¬ AbstractPreprepare.Retiring time tr) :
    (AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok leader time
      tr node).retired = node.retired := by
  unfold AbstractPreprepare.nextNodeLocal
  unfold AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte]
  split_ifs
  · split <;> rfl
  · rfl

theorem nextNodes_dest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
 (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    let n := st.nodes[d]!.get!
    let tr1 := transition1 crypto codec tr ctx0 (some q)
    let tr2 := transition2 crypto codec tr ctx0 (some q)
    let tr3 := transition3 crypto codec tr ctx0 (some q)
    (nextNodes crypto codec ctx0 pcall st tr (some q))[d]! = some ⟨
      AbstractPreprepare.nextNodeLocal crypto codec pcall.pp st.extra.pp
        (decide (LeaderOkC st)) (leader st) st.time tr1 n.pp,
      AbstractEphemeralVote.nextNodeActive pcall.p crypto
        (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes)
          st.extra.p st.nodes.length
        st.time tr2 n.p,
      AbstractEphemeralVote.nextNodeActive pcall.c crypto
        (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes) st.extra.c
          st.nodes.length
        st.time tr3 n.c⟩ := by
  intro n tr1 tr2 tr3
  rw [nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb
    hd, getElem!_def,
    List.getElem?_set_self hd.1, AbstractEphemeralVote.nextNodeLocal,
    AbstractEphemeralVote.nextNodeLocal]

theorem nextNodes_dest_retired {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
 (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    let n := st.nodes[d]!.get!
    let n' := (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get!
    (RetiringStep st tr → n'.pp.recv = none ∧ n'.pp.retired =
        (n.pp.retired || (decide (d = leader st) && st.extra.pp.send.isSome)) ∧
      n'.p =
        { n.p with vproof := none, recv := none, retired := n.p.retired ||
                    n.p.send.isSome } ∧
      n'.c =
        { n.c with vproof := none, recv := none, retired := n.c.retired ||
                    n.c.send.isSome }) ∧
    (¬ RetiringStep st tr →
      n'.pp.retired = n.pp.retired ∧ n'.p.retired = n.p.retired ∧
        n'.c.retired = n.c.retired) ∧
    (n.p.send.isSome → n'.p.send = n.p.send) ∧
    (n.c.send.isSome → n'.c.send = n.c.send) := by
  intro n n'
  have e := nextNodes_dest pcall crypto codec ctx0 st tr q d c l hb hd
  simp only at e
  have hn' : n' = (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! :=
      rfl
  rw [e, Option.get!_some] at hn'
  have hb1 : (transition1 crypto codec tr ctx0 (some q)).base =
      AbstractProtocol3.lockstep1 codec
        (.local_ d (EphemeralBroadcastImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l) := by
    rw [transition1_local crypto codec tr ctx0 q d c l hb]
  obtain ⟨l1, hl1', -⟩ :=
    lockstep1_local codec d (EphemeralBroadcastImplementation.context codec
    (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
  rw [hl1'] at hb1
  refine ⟨fun hr => ?_, fun hr => ?_, fun hp => ?_, fun hp => ?_⟩
  · have h1 := (transition1_retiring crypto codec tr ctx0 q d c l st hb).2 hr
    have h2 := (transition2_retiring crypto codec tr ctx0 q d c l st hb).2 hr
    have h3 := (transition3_retiring crypto codec tr ctx0 q d c l st hb).2 hr
    rw [hn']
    simp only [preprepare_nextNodeLocal_retiring _ _ _ _ _ _ _ _ _ d
      _ l1 hb1 h1, vote_nextNodeActive_retiring _ _ _ _ _ _ _ _ _ h2,
      vote_nextNodeActive_retiring _ _ _ _ _ _ _ _ _ h3]
    exact ⟨trivial, rfl, rfl, rfl⟩
  · have h1 : ¬ AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) := fun h =>
        hr ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    have h2 : ¬ AbstractEphemeralVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)) := fun h =>
        hr ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    have h3 : ¬ AbstractEphemeralVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)) := fun h =>
        hr ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    rw [hn']
    exact ⟨preprepare_nextNodeLocal_retired _ _ _ _ _ _ _ _ _ h1,
      vote_nextNodeActive_retired _ _ _ _ _ _ _ _ _ h2,
      vote_nextNodeActive_retired _ _ _ _ _ _ _ _ _ h3⟩
  · have :=
      vote_nextNodeLocal_send pcall.p crypto (AbstractProtocol3.codec2 codec)
      (computePrepareSend st.nodes) st.extra.p st.nodes.length
        st.time (transition2 crypto codec tr ctx0 (some q)) n.p hp
    rw [AbstractEphemeralVote.nextNodeLocal] at this
    rw [hn']; exact this
  · have :=
      vote_nextNodeLocal_send pcall.c crypto (AbstractProtocol3.codec3 codec)
      (computeCommitSend st.nodes) st.extra.c st.nodes.length
        st.time (transition3 crypto codec tr ctx0 (some q)) n.c hp
    rw [AbstractEphemeralVote.nextNodeLocal] at this
    rw [hn']; exact this

theorem nextNodes_node_facts {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q)
    (id : Nat) (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome) :
    let n := st.nodes[id]!.get!
    let n' := (nextNodes crypto codec ctx0 pcall st tr qy)[id]!.get!
    (n.p.send.isSome → n'.p.send = n.p.send) ∧
    (n.c.send.isSome → n'.c.send = n.c.send) ∧
    (RetiredAt n → RetiredAt n') ∧
    (¬ RetiringStep st tr → (RetiredAt n' ↔ RetiredAt n)) := by
  intro n n'
  have hsame : (nextNodes crypto codec ctx0 pcall st tr qy)[id]! =
      st.nodes[id]! → (n.p.send.isSome → n'.p.send = n.p.send) ∧
      (n.c.send.isSome → n'.c.send = n.c.send) ∧
      (RetiredAt n → RetiredAt n') ∧
      (¬ RetiringStep st tr → (RetiredAt n' ↔ RetiredAt n)) := by
    intro he
    have : n' =
        n := by show (nextNodes crypto codec ctx0 pcall st tr qy)[id]!.get! =
                 _; rw [he]
    rw [this]
    exact ⟨fun _ => rfl, fun _ => rfl, fun h => h, fun _ => Iff.rfl⟩
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · exact hsame (nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
        (by rw [hb]; trivial))
  by_cases hdi : d = id
  · subst hdi
    obtain ⟨q, rfl⟩ := hq d c l hb hid
    obtain ⟨hr, hnr, hp, hc⟩ :=
      nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hb hid
    refine ⟨hp, hc, fun h => ?_, fun h => ?_⟩
    · by_cases hrs : RetiringStep st tr
      · obtain ⟨-, h1, h2, h3⟩ := hr hrs
        unfold RetiredAt at h ⊢
        show n'.pp.retired = true ∨ n'.p.retired = true ∨ n'.c.retired = true
        rw [h1, h2, h3]
        rcases h with h | h | h
        · exact Or.inl (by rw [h]; rfl)
        · exact Or.inr (Or.inl
              (by show (n.p.retired || n.p.send.isSome) = true; rw [h]; rfl))
        · exact Or.inr (Or.inr
              (by show (n.c.retired || n.c.send.isSome) = true; rw [h]; rfl))
      · obtain ⟨h1, h2, h3⟩ := hnr hrs
        unfold RetiredAt at h ⊢
        show n'.pp.retired = true ∨ n'.p.retired = true ∨ n'.c.retired = true
        rw [h1, h2, h3]; exact h
    · obtain ⟨h1, h2, h3⟩ := hnr h
      unfold RetiredAt
      show (n'.pp.retired = true ∨ n'.p.retired = true ∨ n'.c.retired = true) ↔
          _
      rw [h1, h2, h3]
  · exact hsame (nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
        (by rw [hb]; exact hdi))

theorem sends_durable_core {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q) :
    let st' := next pcall crypto codec ctx0 st tr qy
    st'.nodes.length = st.nodes.length ∧
    (∀ id : NodeID, id < st.nodes.length → st'.nodes[id]!.isSome =
        st.nodes[id]!.isSome) ∧
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
      st.nodes[id]!.get!.p.send.isSome → st'.nodes[id]!.get!.p.send =
        st.nodes[id]!.get!.p.send) ∧
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
      st.nodes[id]!.get!.c.send.isSome → st'.nodes[id]!.get!.c.send =
        st.nodes[id]!.get!.c.send) ∧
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
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hq
  rw [hN]
  refine ⟨hlen, fun id _ => hsome id, fun id h => (F id ⟨h.1, h.2.1⟩).1 h.2.2,
    fun id h => (F id ⟨h.1, h.2.1⟩).2.1 h.2.2, fun id h =>
      (F id ⟨h.1, h.2.1⟩).2.2.1 h.2.2,
    fun hr id h => (F id h).2.2.2 hr, ?_, fun hr => ⟨?_, ?_⟩⟩
  · rintro ⟨id, h1, h2, h3⟩
    exact ⟨id, hlen ▸ h1, (hsome id).trans h2, (F id ⟨h1, h2⟩).2.2.1 h3⟩
  · rintro ⟨id, h1, h2, h3⟩
    have h1' : id < st.nodes.length := hlen ▸ h1
    have h2' : st.nodes[id]!.isSome := (hsome id).symm.trans h2
    exact ⟨id, h1', h2', ((F id ⟨h1', h2'⟩).2.2.2 hr).1 h3⟩
  · rintro ⟨id, h1, h2, h3⟩
    exact ⟨id, hlen ▸ h1, (hsome id).trans h2, ((F id ⟨h1, h2⟩).2.2.2 hr).2 h3⟩

theorem reachable_invar_next_preprepare_delivered
    {M1 M2 M3 P1 P2 P3 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (h2 :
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
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy
    NodesInvar st' ∧ st'.extra.p.deadline.isSome →
        AllPreprepareDeliveredU st'.nodes := by
  intro spec1 spec2 spec3 ctx0 pcall st' ⟨hni, hd⟩ id ⟨hil, his, hnr⟩
  have hpd := h1.pDeadline
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  replace hE : st'.extra = nextExtra crypto codec ctx0 pcall st tr qy
    (nextNodes crypto codec ctx0 pcall st tr qy) := hE
  have hlen := nextNodes_length pcall crypto codec ctx0 st tr qy
  have hq := queryValidity_some crypto codec _ st tr.base qy h2
  have hid' : id < st.nodes.length ∧ st.nodes[id]!.isSome := by
    refine ⟨hlen ▸ hN ▸ hil, ?_⟩
    rw [← nextNodes_isSome pcall crypto codec ctx0 st tr qy id, ← hN]; exact his
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hq id hid'
  have hnr0 : ¬ RetiredAt st.nodes[id]!.get! :=
      fun h => hnr (by rw [hN]; exact F.2.2.1 h)
  show st'.nodes[id]!.get!.pp.recv.isSome
  by_cases hsd : st.extra.p.deadline.isSome
  ·
    obtain ⟨-, -, hallU, -, hun⟩ := hpd hsd
    have hpp := hallU id ⟨hid'.1, hid'.2, hnr0⟩
    rw [hN]
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · rw [nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
          (by rw [hb]; trivial)]
      exact hpp
    · by_cases hdi : d = id
      · subst hdi
        obtain ⟨q, rfl⟩ := hq d c l hb hid'
        have hpsend : st.nodes[d]!.get!.p.send.isSome := (hun d hid').1
        by_cases hrs : RetiringStep st tr
        · exfalso; apply hnr; rw [hN]
          obtain ⟨-, -, h2', -⟩ :=
            (nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c
                l hb hid').1 hrs
          unfold RetiredAt
          exact Or.inr (Or.inl
              (by rw [h2']; show (_ || _) = true; rw [hpsend, Bool.or_true]))
        · rw [nextNodes_dest pcall crypto codec ctx0 st tr q d c l hb hid',
              Option.get!_some]
          rw [preprepare_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ hpp
            (fun h => hrs
                ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1
                    h))]
          exact hpp
      · rw [nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
            (by rw [hb]; exact hdi)]
        exact hpp
  ·
    have hsend : (if (computePrepareSend st'.nodes).isSome ∧
        UnanimousPrepare st'.nodes (computePrepareSend st'.nodes).get!
        then computePrepareSend st'.nodes else none).isSome := by
      have hd' : st'.extra.p.deadline.isSome := hd
      rw [hE] at hd'
      rw [hN]
      unfold nextExtra at hd'
      split at hd'
      · split at hd'
        · exact vote_nextExtra_deadline _ _ _ _ _ _ _ _ _ _ _
            (Or.inr (Option.not_isSome_iff_eq_none.mp hsd)) hd'
        · exact absurd hd' hsd
      · exact absurd hd' hsd
    have hu :
        UnanimousPrepare st'.nodes (computePrepareSend st'.nodes).get! := by
      split at hsend
      · rename_i hh; exact hh.2
      · exact absurd hsend (by simp)
    have hps := (hu id ⟨hil, his⟩).1
    exact ((hni id ⟨hil, his⟩).pSendRecv hnr hps).1
theorem interruptWake_not_send (ctrl : EphemeralBroadcastAPI.InterruptR)
    (u : PreprepareAPI.UnsealQ) (v : ViewValue) (pf : ViewProof) :
    EphemeralBroadcastImplementation.interruptWake ctrl u ≠ .send v pf := by
  unfold EphemeralBroadcastImplementation.interruptWake
  cases ctrl
  · dsimp only; split <;> simp
  · simp
  · dsimp only; split <;> simp

theorem prepareInterruptHelper_send (q : Query)
    (c : EphemeralBroadcastAPI.Context) (evt : Event) (v : ViewValue)
    (pf : ViewProof)
    (h : EphemeralBroadcastImplementation.prepareInterruptHelper q c
        evt = .send v pf) : (q.pp.nowSendableMessage c.unseal_ ()).isSome ∧
    pf = (q.pp.nowSendableMessage c.unseal_ ()).get!.2.2 := by
  unfold EphemeralBroadcastImplementation.prepareInterruptHelper at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4
  · exact absurd h (interruptWake_not_send _ _ _ _)
  · simp only [EphemeralVoteAPI.InterruptR.send.injEq] at h
    exact ⟨h4, h.2.symm⟩

theorem commitInterruptHelper_send (q : Query)
    (c : EphemeralBroadcastAPI.Context) (evt : Event) (v : ViewValue)
    (pf : ViewProof)
    (h : EphemeralBroadcastImplementation.commitInterruptHelper q c
        evt = .send v pf) : (q.p.nowSendableMessage
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)).isSome ∧
    pf = (q.p.nowSendableMessage
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)).get!.2.1 := by
  unfold EphemeralBroadcastImplementation.commitInterruptHelper at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4 h5
  · exact absurd h (interruptWake_not_send _ _ _ _)
  · simp only [EphemeralVoteAPI.InterruptR.send.injEq] at h
    exact ⟨h5, h.2.symm⟩

theorem contextStepOk_lockstep2 {M1 M2 M3 C1 C3 Private Nonce : Type} {hash : Runtime.Hasher}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 EphemeralVoteAPI.Context C3)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractEphemeralVote.ExtraTransition Private)
    (node : AbstractEphemeralVote.Node) (h : ¬ ctx.p.retire () = true →
        AbstractEphemeralVote.ValidSendContext hash ctx.p)
    (hr : node.retired = true → ctx.p.retire () = true) :
    AbstractEphemeralVote.ContextStepOk hash node
      ({ base := AbstractProtocol3.lockstep2 codec (.local_ d ctx l), abs :=
          a } :
        AbstractEphemeralVote.Transition Private Nonce) := by
  unfold AbstractEphemeralVote.ContextStepOk AbstractEphemeralVote.RetireOk
    AbstractProtocol3.lockstep2
  cases l <;> dsimp only <;> (try split_ifs) <;> exact ⟨fun hh => h hh.2, hr⟩

theorem contextStepOk_lockstep3 {M1 M2 M3 C1 C2 Private Nonce : Type} {hash : Runtime.Hasher}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 EphemeralVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractEphemeralVote.ExtraTransition Private)
    (node : AbstractEphemeralVote.Node) (h : ¬ ctx.c.retire () = true →
        AbstractEphemeralVote.ValidSendContext hash ctx.c)
    (hr : node.retired = true → ctx.c.retire () = true) :
    AbstractEphemeralVote.ContextStepOk hash node
      ({ base := AbstractProtocol3.lockstep3 codec (.local_ d ctx l), abs :=
          a } :
        AbstractEphemeralVote.Transition Private Nonce) := by
  unfold AbstractEphemeralVote.ContextStepOk AbstractEphemeralVote.RetireOk
    AbstractProtocol3.lockstep3
  cases l <;> dsimp only <;> (try split_ifs) <;> exact ⟨fun hh => h hh.2, hr⟩

theorem vote_contextStepOk_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce)
    (q : Query) (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hl : LatchStep st tr) (h2 :
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
       (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol3.QueryOk
          (spec1.Qyp crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
          (spec2.Qyp crypto (AbstractProtocol3.codec2 codec) pcall0.p)
          (spec3.Qyp crypto (AbstractProtocol3.codec3 codec) pcall0.c)) st
          tr.base (some q))
    (hb : tr.base = .local_ d c l) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let tr2 := transition2 crypto codec tr ctx0 (some q)
    let tr3 := transition3 crypto codec tr ctx0 (some q)
    let evt2 := EnumeratedNetwork.transitionEvent crypto tr2.base
    AbstractEphemeralVote.ContextStepOk crypto.hash (pNodeAt st tr) tr2 ∧
      (ValidPrepareContext st.nodes
        (EphemeralBroadcastImplementation.prepareContext q c evt2)
        → AbstractEphemeralVote.ContextStepOk crypto.hash (cNodeAt st tr) tr3) := by
  intro spec1 spec2 spec3 ctx0 tr2 tr3 evt2
  obtain ⟨hv1, hv2⟩ :=
      queryValidity_local crypto codec _ st tr.base (some q) d c l hb h2
  have hd : d < st.nodes.length ∧ st.nodes[d]!.isSome := by
    by_contra hn; exact absurd (hv2 hn) (by simp)
  obtain ⟨q', hq', hok⟩ := hv1 hd
  cases hq'
  obtain ⟨hok1, hok2, _⟩ := hok
  have hpp := AbstractPreprepare.nowSendable_old (hok1.1 c.unseal_)
  have hnode : (AbstractProtocol3.state2 st).nodes[d]!.get! =
      st.nodes[d]!.get!.p := by
    show (AbstractProtocol3.nodes2 st.nodes)[d]!.get! = _
    rw [getElem!_nodes2]
    cases st.nodes[d]! <;> rfl
  have hlat : RetiredAt st.nodes[d]!.get! → c.retire () = true :=
    latchStep_local st tr d c l hl hb hd
  have hp : ¬ c.retire () = true → _ := fun hnr =>
    AbstractEphemeralVote.nowSendableMessageOkAt_old.1
      (AbstractEphemeralVote.queryValid_sendable_old hok2.1
          (fun ⟨_, _, hret⟩ => hnr (hlat (by
        unfold RetiredAt; rw [hnode] at hret; exact Or.inr (Or.inl hret))))
        (EphemeralBroadcastAPI.checkViewProof c.unseal_))
  generalize hevt : EnumeratedNetwork.transitionEvent crypto tr.base = evt at hpp hp
  have htr2 :
      tr2 = AbstractNetwork.Transition.mk (AbstractProtocol3.lockstep2 codec
      (.local_ d (EphemeralBroadcastImplementation.context codec evt q c) l))
        tr.abs.p := by
    simp only [tr2, transition2, hb, ← hevt]
  have htr3 :
      tr3 = AbstractNetwork.Transition.mk (AbstractProtocol3.lockstep3 codec
      (.local_ d (EphemeralBroadcastImplementation.context codec evt q c) l))
        tr.abs.c := by
    simp only [tr3, transition3, hb, ← hevt]
  rw [pNodeAt_local st tr d c l hb hd, cNodeAt_local st tr d c l hb hd]
  constructor
  · rw [htr2]
    apply contextStepOk_lockstep2
    · intro _
      show AbstractEphemeralVote.ValidSendContext crypto.hash
        (EphemeralBroadcastImplementation.prepareContext q c evt)
      unfold AbstractEphemeralVote.ValidSendContext
      split
      next v pf heq =>
        obtain ⟨hs, hpf⟩ := prepareInterruptHelper_send q c evt v pf heq
        have hacc := (hpp.1.mp hs).2.2
        have hget := hpp.2 hs
        refine ⟨?_, nofun⟩
        cases evt with
        | message msg sigs =>
          show (c.unseal_ pf ()).isSome
          rw [hpf, hget]; exact hacc.2.2.2.1
        | _ => simp only [AbstractPreprepare.AcceptMessage] at hacc
      · trivial
    · intro h; exact hlat (by unfold RetiredAt; exact Or.inr (Or.inl h))
  · intro hvp
    rw [htr3]
    apply contextStepOk_lockstep3
    · intro hnr
      have hp := hp hnr
      show AbstractEphemeralVote.ValidSendContext crypto.hash
        (EphemeralBroadcastImplementation.commitContext q c evt)
      unfold AbstractEphemeralVote.ValidSendContext
      split
      next v pf heq =>
        obtain ⟨hs, hpf⟩ := commitInterruptHelper_send q c evt v pf heq
        have hacc := hp.1.mp hs
        have hget := (hp.2 hs).2
        refine ⟨?_, hok2.2⟩
        cases evt with
        | message msg sigs =>
          have hvs : st.nodes[d]!.get!.p.vproof.isSome := by
            rw [← hnode]; exact hacc.2.2.2.2.1
          rw [hnode] at hget; simp only [hvs, ↓reduceIte] at hget
          show (c.unseal_ pf ()).isSome
          rw [hpf, hget]
          exact hvp d hd hvs
        | _ => simp only [and_false] at hacc
      · trivial
    · intro h; exact hlat (by unfold RetiredAt; exact Or.inr (Or.inr h))

private theorem vote_nextNodeLocal_recv_char {Private Message Nonce : Type}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr) :
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time tr
        node).recv = node.recv ∨
    (node.recv = none ∧ ∃ d ctx cr src lmsg ps, tr.base = .local_ d ctx
      (.message cr src lmsg ps) ∧
      AbstractEphemeralVote.AcceptCertificateHelper codec
        (EphemeralBroadcastAPI.checkViewProof ctx.unseal_) vv ex.priv send
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps src) ∧
      let sigs := EnumeratedNetwork.signMessages crypto ps src
      let vote := (vv.decode lmsg sigs).get!
      let cert : ValueCertificate :=
        { view := ex.params.view, votedata := vote.raw,
          voters := vv.newCertificate ex.priv d vote.src vote.raw sigs }
      vv.certx ex.priv cert = some vote.val ∧
      (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
        tr node).recv = some (cert, vote.val)) := by
  generalize hR :
      (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
      tr node).recv = R
  rw [AbstractEphemeralVote.nextNodeLocal] at hR
  unfold AbstractEphemeralVote.nextNodeActive at hR
  simp only [hnr, ↓reduceIte] at hR
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, _ | _ | ⟨cr, src, lmsg, ps⟩⟩
  · left; simpa only [apply_ite AbstractEphemeralVote.Node.recv, ite_self]
        using hR.symm
  all_goals simp
      only [EnumeratedNetwork.transitionEvent, apply_ite AbstractEphemeralVote.Node.recv]
      at hR
  all_goals generalize ctx.interrupt () = ctrl at hR
  all_goals cases ctrl
  all_goals simp only [ite_self] at hR
  all_goals try (left; exact hR.symm)
  all_goals split_ifs at hR with h1 h2 h3 h4
  all_goals try (left; exact hR.symm)
  all_goals
    right
    obtain ⟨hr1, hr2⟩ := h4
    refine ⟨by simpa [Option.isNone_iff_eq_none] using hr1.2.2.2.1, _, _, _, _,
                _, _, rfl, hr1, hr2,
      hR.symm⟩

theorem vote_nextNodeLocal_recv {Private Message Nonce : Type}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr) (h : node.recv.isSome) :
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time tr
        node).recv.isSome := by
  rcases vote_nextNodeLocal_recv_char vv crypto codec send ex size time tr node
      hnr with h' | ⟨h0, -⟩
  · rw [h']; exact h
  · rw [h0] at h; cases h

theorem reachable_invar_next_prepare_delivered {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
 (h3 : InterpretContextOkDeadline st) (h4 :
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
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy
    NodesInvar st' ∧ st'.extra.c.deadline.isSome →
        AllPrepareDeliveredU st'.nodes := by
  intro spec1 spec2 spec3 ctx0 pcall st' ⟨hni, hd⟩ id ⟨hil, his, hnr⟩
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  replace hE : st'.extra = nextExtra crypto codec ctx0 pcall st tr qy
    (nextNodes crypto codec ctx0 pcall st tr qy) := hE
  have hlen := nextNodes_length pcall crypto codec ctx0 st tr qy
  have hq := queryValidity_some crypto codec _ st tr.base qy h4
  have hid' : id < st.nodes.length ∧ st.nodes[id]!.isSome := by
    refine ⟨hlen ▸ hN ▸ hil, ?_⟩
    rw [← nextNodes_isSome pcall crypto codec ctx0 st tr qy id, ← hN]; exact his
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hq id hid'
  have hnr0 : ¬ RetiredAt st.nodes[id]!.get! :=
      fun h => hnr (by rw [hN]; exact F.2.2.1 h)
  show st'.nodes[id]!.get!.p.recv.isSome
  by_cases hsd : st.extra.c.deadline.isSome
  ·
    obtain ⟨-, -, hallU, -, hun⟩ := h3 hsd
    have hpr := hallU id ⟨hid'.1, hid'.2, hnr0⟩
    rw [hN]
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · rw [nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
          (by rw [hb]; trivial)]
      exact hpr
    · by_cases hdi : d = id
      · subst hdi
        obtain ⟨q, rfl⟩ := hq d c l hb hid'
        have hcsend : st.nodes[d]!.get!.c.send.isSome := (hun d hid').1
        by_cases hrs : RetiringStep st tr
        · exfalso; apply hnr; rw [hN]
          obtain ⟨-, -, -, h3'⟩ :=
            (nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c
                l hb hid').1 hrs
          unfold RetiredAt
          exact Or.inr (Or.inr
              (by rw [h3']; show (_ || _) = true; rw [hcsend, Bool.or_true]))
        · rw [nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb
            hid', getElem!_def, List.getElem?_set_self hid'.1]
          exact vote_nextNodeLocal_recv _ _ _ _ _ _ _ _ _
            (fun h => hrs
                ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h))
            hpr
      · rw [nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
            (by rw [hb]; exact hdi)]
        exact hpr
  ·
    have hsend : (if (computeCommitSend st'.nodes).isSome ∧
        UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get!
        then computeCommitSend st'.nodes else none).isSome := by
      have hd' : st'.extra.c.deadline.isSome := hd
      rw [hE] at hd'
      rw [hN]
      unfold nextExtra at hd'
      split at hd'
      · split at hd'
        · exact vote_nextExtra_deadline _ _ _ _ _ _ _ _ _ _ _
            (Or.inr (Option.not_isSome_iff_eq_none.mp hsd)) hd'
        · exact absurd hd' hsd
      · exact absurd hd' hsd
    have hu : UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get! := by
      split at hsend
      · rename_i hh; exact hh.2
      · exact absurd hsend (by simp)
    have hcs := (hu id ⟨hil, his⟩).1
    exact ((hni id ⟨hil, his⟩).cSendRecv hnr hcs).1

theorem next_global_time {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (h : tr.base = .global g) :
    ((next pcall crypto codec ctx0 st tr qy).time = st.time ∨
      (TickOk st ∧ (next pcall crypto codec ctx0 st tr qy).time =
          st.time + 1)) ∧
    ((next pcall crypto codec ctx0 st tr qy).stable = st.stable ∨
      (next pcall crypto codec ctx0 st tr qy).stable = true) := by
  unfold next
  rw [h]
  cases g <;> by_cases hc : TickOk st <;> simp [hc]

theorem next_local_time {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l) :
    (next pcall crypto codec ctx0 st tr qy).time = st.time ∧
    (next pcall crypto codec ctx0 st tr qy).stable = st.stable := by
  rw [next_local pcall crypto codec ctx0 st tr qy d c l h]
  exact ⟨rfl, rfl⟩

theorem nextExtra_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    nextExtra crypto codec ctx0 pcall st tr (some q) nodes' =
      let leader := EphemeralBroadcastRestriction.leader st
      let leaderok :=
        decide (leader < st.nodes.length ∧ st.nodes[leader]!.isSome)
      let psend0 := computePrepareSend st.nodes
      let psend0' := computePrepareSend nodes'
      let psend := if psend0.isSome ∧ UnanimousPrepare st.nodes psend0.get! then psend0 else none
      let psend' := if psend0'.isSome ∧ UnanimousPrepare nodes' psend0'.get! then psend0' else none
      let csend0 := computeCommitSend st.nodes
      let csend0' := computeCommitSend nodes'
      let csend := if csend0.isSome ∧ UnanimousCommit st.nodes csend0.get! then csend0 else none
      let csend' := if csend0'.isSome ∧ UnanimousCommit nodes' csend0'.get! then csend0' else none
      let tr1 := transition1 crypto codec tr ctx0 (some q)
      let tr2 := transition2 crypto codec tr ctx0 (some q)
      let tr3 := transition3 crypto codec tr ctx0 (some q)
      let evt1 := EnumeratedNetwork.transitionEvent crypto tr1.base
      ⟨{ AbstractPreprepare.nextExtra st.extra.pp st.stable st.time st.delay
          (decide (AbstractPreprepare.InterruptTransitionOk leader leaderok
              st.extra.pp tr1))
          (decide (AllPreprepareDelivered nodes')) tr.abs.pp.deadline
          (EphemeralBroadcastImplementation.preprepareInterrupt c evt1)
          (decide (AbstractPreprepare.Retiring st.time tr1))
          (decide (AbstractPreprepare.Retiring st.time tr1 ∧ d = leader)) with
        priv := tr.abs.pp.priv },
       AbstractEphemeralVote.nextExtra pcall.p.certx st.stable st.time
        st.delay st.extra.p
        (decide (PerturbPrepareProtocolStable st tr2))
        psend psend' (decide (AllPrepareDelivered nodes'))
        (decide (AbstractEphemeralVote.Retiring st.time tr2)) tr.abs.p,
       AbstractEphemeralVote.nextExtra pcall.c.certx st.stable st.time
        st.delay st.extra.c
        (decide (PerturbCommitProtocolStable st tr3))
        csend csend' (decide (AllCommitDelivered nodes'))
        (decide (AbstractEphemeralVote.Retiring st.time tr3)) tr.abs.c⟩ := by
  unfold nextExtra
  split
  next d' c' l' q' hb hq =>
    rw [hb] at h
    cases h
    cases hq
    rw [ite_eq_left hd]
  next hn => exact (hn d c l q h rfl).elim

theorem preprepare_nextExtra_facts {Private : Type}
    (ex : AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (newsend delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) (hlr : leaderRetiring = false)
    (hns : newsend = true → ex.send.isNone) :
    let ex' := AbstractPreprepare.nextExtra ex stable time delay
      newsend delivered' deadline interrupt retiring leaderRetiring
    (ex.send.isSome → ex'.send = ex.send) ∧
    (ex'.send.isSome → ex.send.isSome ∨ newsend = true) ∧
    (ex'.deadline.isSome → stable = true ∧ delivered' = false ∧
      (ex'.deadline = ex.deadline ∨
        (time ≤ ex'.deadline.get! + 1 ∧ ex'.deadline.get! ≤ time + delay))) ∧
    (ex'.send.isNone → ex.deadline.isNone → ex'.deadline.isNone) := by
  intro ex'
  have hex : ex' = AbstractPreprepare.nextExtra ex stable time delay newsend
    delivered' deadline interrupt retiring leaderRetiring := rfl
  clear_value ex'
  unfold AbstractPreprepare.nextExtra at hex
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
      else if (stable && ex.deadline.isSome && !retiring) = true then
        { ex with send := (if b then sv else ex.send) }
      else if (if b then sv else ex.send).isSome then
        { ex with
          send := (if b then sv else ex.send),
          deadline := (if deadline.isSome = true ∧ time ≤ deadline.get! + 1 ∧
              deadline.get! ≤ time + delay ∧
              (ex.deadline.isSome = true → deadline.get! ≤ ex.deadline.get!) then deadline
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
    (tr : AbstractEphemeralVote.ExtraTransition Private)
    (h : (AbstractEphemeralVote.nextDeadline pstable' time delay deadline send
      newsend delivered' tr).isSome = true) :
    let d := (AbstractEphemeralVote.nextDeadline pstable' time delay
      deadline send newsend delivered' tr).get!
    (deadline.isSome ∧ d = deadline.get!) ∨ (time ≤ d ∧
          (d ≤ time + delay + delay + 2 ∨
          (deadline.isSome ∧ d ≤ deadline.get!))) := by
  intro d
  have hd : d = (AbstractEphemeralVote.nextDeadline pstable' time delay
      deadline send newsend delivered' tr).get! := rfl
  clear_value d
  subst hd
  unfold Time at *
  have hacq :
      time ≤ (if AbstractEphemeralVote.ValidAcquireDeadline time delay tr then
        tr.deadline.get! else time) ∧
      (if AbstractEphemeralVote.ValidAcquireDeadline time delay tr then
        tr.deadline.get! else time) ≤ time + delay + delay + 2 := by
    split_ifs with v
    · exact v.2
    · exact
          ⟨le_refl _, by simp only [Nat.add_assoc]; exact Nat.le_add_right _ _⟩
  unfold AbstractEphemeralVote.nextDeadline at h ⊢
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
    generalize (if AbstractEphemeralVote.ValidAcquireDeadline time delay tr then
      tr.deadline.get! else time) = t0 at hacq ⊢
    exact Or.inr ⟨hacq.1, Or.inl hacq.2⟩
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases c4 : tr.deadline.isSome = true
  · simp only [c4, ↓reduceIte] at h ⊢
    generalize (if AbstractEphemeralVote.ValidAcquireDeadline time delay tr then
      tr.deadline.get! else time) = t0 at h hacq ⊢
    split_ifs with c5
    · exact Or.inl ⟨c5.1, rfl⟩
    · simp only [Option.get!_some]
      exact Or.inr ⟨hacq.1, Or.inl hacq.2⟩
  · simp [c4] at h

theorem vote_nextExtra_facts {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractEphemeralVote.ExtraState Private)
    (perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring : Bool)
    (tr : AbstractEphemeralVote.ExtraTransition Private)
    (hr : retiring = false) :
    let ex' := AbstractEphemeralVote.nextExtra certx stable time delay ex
      perturb send send' delivered' retiring tr
    (delivered' = true → ex'.deadline = none) ∧
    (ex'.deadline.isSome → send'.isSome ∧
      ((ex.deadline.isSome ∧ ex'.deadline.get! = ex.deadline.get!) ∨
        (time ≤ ex'.deadline.get! ∧
          (ex'.deadline.get! ≤ time + delay + delay + 2 ∨
          (ex.deadline.isSome ∧ ex'.deadline.get! ≤ ex.deadline.get!))))) := by
  intro ex'
  have hex : ex' = AbstractEphemeralVote.nextExtra certx stable time delay ex
      perturb send send' delivered' retiring tr := rfl
  clear_value ex'
  unfold AbstractEphemeralVote.nextExtra at hex
  simp only [hr, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hex
  subst hex
  refine ⟨fun hd => ?_, fun h => ?_⟩
  · dsimp only
    split_ifs <;>
        first | rfl | (unfold AbstractEphemeralVote.nextDeadline; simp [hd])
  · dsimp only at h ⊢
    split_ifs at h ⊢ with h1
    all_goals first
      | (simp at h)
      | (refine ⟨by simpa [Option.isNone_iff_eq_none, ← Option.isSome_iff_ne_none] using h1, ?_⟩
         exact nextDeadline_some_bound _ _ _ _ _ _ _ _ h)

theorem nodeOk_frame {P1 P2 P3 : Type} (st st' : State P1 P2 P3) (id : NodeID)
    (node : Node) (h : NodeOk st id node) (hn : st'.nodes = st.nodes)
    (he : st'.extra = st.extra) : NodeOk st' id node := by
  have hL : leader st' = leader st := by unfold leader; rw [hn, he]
  have hC : LeaderOkC st' = LeaderOkC st := by unfold LeaderOkC; rw [hL, hn]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  exact ⟨a1, a2, a3, a4, by rw [hC, he]; exact a5, by rw [hC, he]; exact a6,
    by rw [hn]; exact a7, a8, a9, by rw [hn]; exact a10,
    by rw [hC, he]; exact a11, by rw [hL]; exact a12, a13, a14⟩

theorem ctxNodeOk_frame {P1 P2 P3 : Type} (st st' : State P1 P2 P3)
    (node : Node) (h : CtxNodeOk st node) (hn : st'.nodes = st.nodes)
    (he : st'.extra = st.extra) : CtxNodeOk st' node := by
  have hC : LeaderOkC st' = LeaderOkC st := by
    unfold LeaderOkC leader; rw [hn, he]
  obtain ⟨a1, a2, a3, a4⟩ := h
  exact ⟨by rw [he]; exact a1, by rw [hn]; exact a2, a3,
    by rw [hC, he]; exact a4⟩

theorem sane_frame {P1 P2 P3 : Type} (st st' : State P1 P2 P3)
    (h : Sane st) (hn : st'.nodes = st.nodes) (he : st'.extra = st.extra)
    (hd : st'.delay = st.delay)
    (ht : st'.time = st.time ∨ (TickOk st ∧ st'.time = st.time + 1))
    (hs : st'.stable = st.stable ∨ st'.stable = true) : Sane st' := by
  obtain ⟨hni, hv1, hv2, hppl, hppd, hlr, hppdl, hsm, hpdl, hpdel, hppdel,
    hcn, hcdl⟩ := h
  have hL : leader st' = leader st := by unfold leader; rw [hn, he]
  unfold LeaderOkC at hppl
  refine ⟨fun id => ?_, ?_, ?_, ?_, ?_, ?_, fun h => ?_, ?_, fun h => ?_, ?_,
    ?_, fun id => ?_, fun h => ?_⟩
  all_goals try simp only [LeaderOkC, hL, hn, he, hd]
  all_goals try assumption
  · intro hid
    rw [hn] at hid ⊢
    exact nodeOk_frame st st' id _ (hni id hid) hn he
  · rw [he] at h
    obtain ⟨a, b, c, e⟩ := hppdl h
    refine ⟨?_, ?_, ?_, e⟩
    · rcases ht with ht | ⟨htk, ht⟩ <;> rw [ht]
      · exact a
      · have := htk.1 h; unfold Time at *; omega
    · rcases
          ht with ht
                   | ⟨_, ht⟩ <;> rw [ht] <;> unfold Time at * <;> omega
    · rcases hs with hs | hs <;> rw [hs]; exact c
  · rw [he] at h
    obtain ⟨a, b, c, e⟩ := hpdl h
    refine ⟨?_, ?_, c, e⟩
    · rcases ht with ht | ⟨htk, ht⟩ <;> rw [ht]
      · exact a
      · have := htk.2.1 h; unfold Time at *; omega
    · rcases
          ht with ht
                   | ⟨_, ht⟩ <;> rw [ht] <;> unfold Time at * <;> omega
  · intro hid
    rw [hn] at hid ⊢
    exact ctxNodeOk_frame st st' _ (hcn id hid) hn he
  · rw [he] at h
    obtain ⟨a, b, c, e, f⟩ := hcdl h
    refine ⟨?_, ?_, c, e, f⟩
    · rcases ht with ht | ⟨htk, ht⟩ <;> rw [ht]
      · exact a
      · have := htk.2.2 h; unfold Time at *; omega
    · rcases
          ht with ht
                   | ⟨_, ht⟩ <;> rw [ht] <;> unfold Time at * <;> omega

theorem interruptTransitionOk_leaderok {Private Nonce : Type} (leader : NodeID)
    (leaderok : Bool) (ex : AbstractPreprepare.ExtraState Private)
    (tr : AbstractPreprepare.Transition Private Nonce)
    (h : AbstractPreprepare.InterruptTransitionOk leader leaderok ex tr) :
    leaderok = true ∧ ex.send.isNone := by
  unfold AbstractPreprepare.InterruptTransitionOk at h
  split at h
  · exact ⟨h.2.1, h.2.2.2.1⟩
  · exact h.elim

theorem nextExtra_local_pp {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hlr : ¬ (AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) ∧ d = leader st)) :
    let ex' := (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').pp
    (st.extra.pp.send.isSome → ex'.send = st.extra.pp.send) ∧
    (ex'.send.isSome → st.extra.pp.send.isSome ∨
      (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)) ∧
    (ex'.deadline.isSome → st.stable = true ∧ ¬ AllPreprepareDelivered nodes' ∧
      (ex'.deadline = st.extra.pp.deadline ∨
        (st.time ≤ ex'.deadline.get! + 1 ∧ ex'.deadline.get! ≤
            st.time + st.delay))) ∧
    (ex'.send.isNone → st.extra.pp.deadline.isNone → ex'.deadline.isNone) ∧
    ex'.params = st.extra.pp.params := by
  intro ex'
  have hex : ex' = _ := congrArg JoinProgram3.X3.pp
    (nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd)
  clear_value ex'
  subst hex
  dsimp only
  have hns : decide (AbstractPreprepare.InterruptTransitionOk (leader st)
      (decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
        st.extra.pp
      (transition1 crypto codec tr ctx0 (some q))) = true →
        st.extra.pp.send.isNone := by
    intro hi; exact
        (interruptTransitionOk_leaderok _ _ _ _ (of_decide_eq_true hi)).2
  obtain ⟨a, b, e, f⟩ :=
    preprepare_nextExtra_facts st.extra.pp st.stable st.time st.delay _
    (decide (AllPreprepareDelivered nodes')) tr.abs.pp.deadline _ _ _
      (decide_eq_false hlr) hns
  refine ⟨a, fun hs => ?_, fun hs => ?_, f, preprepare_nextExtra_params ..⟩
  · rcases b hs with b | b
    · exact Or.inl b
    · exact Or.inr (of_decide_eq_true
        (interruptTransitionOk_leaderok _ _ _ _ (of_decide_eq_true b)).1)
  · obtain ⟨e1, e2, e3⟩ := e hs
    exact ⟨e1, of_decide_eq_false e2, e3⟩

theorem nextExtra_local_pp_send {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    let ex' := (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').pp
    (AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) ∧
      d = leader st → ex'.send = none ∧ ex'.deadline = none) ∧
    (d ≠ leader st ∨ ((∃ t, l = .timeout t) ∧ ¬ RetiringStep st tr) →
      ex'.send = st.extra.pp.send) := by
  intro ex'
  have hex : ex' = _ := congrArg JoinProgram3.X3.pp
    (nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd)
  clear_value ex'
  subst hex
  dsimp only
  constructor
  · intro hlr
    unfold AbstractPreprepare.nextExtra
    simp only [decide_eq_true hlr, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  · intro hne
    have hni : ¬ AbstractPreprepare.InterruptTransitionOk (leader st)
        (decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
          st.extra.pp
        (transition1 crypto codec tr ctx0 (some q)) := by
      rw [transition1_local crypto codec tr ctx0 q d c l h]
      obtain ⟨l', hl', -⟩ :=
        lockstep1_local codec d (EphemeralBroadcastImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
      unfold AbstractPreprepare.InterruptTransitionOk
      simp only [hl']
      rcases hne with hne | ⟨⟨t, rfl⟩, -⟩
      · exact fun hh => hne hh.2.2.1
      · rintro ⟨hh, -⟩
        unfold AbstractProtocol3.lockstep1 at hl'
        simp only [EnumeratedNetwork.Transition.local_.injEq] at hl'
        rw [← hl'.2.2] at hh; exact hh
    have hnl : ¬ (AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) ∧ d = leader st) := by
      rintro ⟨hh, rfl⟩
      rcases hne with hne | ⟨-, hnr⟩
      · exact hne rfl
      · exact hnr
            ((transition1_retiring crypto codec tr ctx0 q _ c l st h).1 hh)
    unfold AbstractPreprepare.nextExtra
    simp only [decide_eq_false hni, decide_eq_false hnl, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

theorem nextExtra_local_p {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hr : ¬ AbstractEphemeralVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q))) :
    let ex' := (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').p
    (AllPrepareDelivered nodes' → ex'.deadline = none) ∧
    (ex'.deadline.isSome → (computePrepareSend nodes').isSome ∧
      UnanimousPrepare nodes' (computePrepareSend nodes').get! ∧
      ((st.extra.p.deadline.isSome ∧ ex'.deadline.get! =
        st.extra.p.deadline.get!) ∨ (st.time ≤ ex'.deadline.get! ∧
          (ex'.deadline.get! ≤ st.time + st.delay + st.delay + 2 ∨
          (st.extra.p.deadline.isSome ∧ ex'.deadline.get! ≤
              st.extra.p.deadline.get!))))) ∧
    ex'.params = st.extra.p.params := by
  intro ex'
  have hex : ex' = _ := congrArg JoinProgram3.X3.p
    (nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd)
  clear_value ex'
  subst hex
  dsimp only
  obtain ⟨b, e⟩ := vote_nextExtra_facts pcall.p.certx st.stable st.time st.delay
    st.extra.p _ _
    _ (decide (AllPrepareDelivered nodes')) _ tr.abs.p (decide_eq_false hr)
  refine ⟨fun hd => b (decide_eq_true hd), fun hs => ?_, rfl⟩
  obtain ⟨e1, e2⟩ := e hs
  split at e1
  · rename_i hh; exact ⟨hh.1, hh.2, e2⟩
  · simp at e1

theorem vote_nextNodeLocal_recv_cases {Private Message Nonce : Type} {hash : Runtime.Hasher}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr)
    (hs : AbstractEphemeralVote.ContextStepOk hash node tr) :
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time tr
        node).recv = node.recv ∨ (node.recv = none ∧ send.isSome ∧ ∃ cert,
      (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
        tr node).recv = some (cert, send.get!)) := by
  rcases vote_nextNodeLocal_recv_char vv crypto codec send ex size time
      tr node hnr with
    h' | ⟨h0, d, ctx, cr, src, lmsg, ps, -, hacc, -, hr⟩
  · exact Or.inl h'
  · exact Or.inr ⟨h0, hacc.1, _, by rw [hr, hacc.2.2.2.2.2]⟩

theorem preprepare_nextNodeLocal_cases {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : AbstractPreprepare.PrivateCall Private)
    (ex : AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : AbstractPreprepare.Transition Private Nonce)
    (node : AbstractPreprepare.Node)
    (hr : ¬ AbstractPreprepare.Retiring time tr) :
    AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok leader time
      tr node = node ∨
    (node.recv = none ∧ ∃ d ctx l msg sigs, tr.base = .local_ d ctx l ∧
      EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs ∧
      AbstractPreprepare.AcceptMessage codec ctx.unseal_ priv ex leaderok node d
        (.message msg sigs) ∧
      (AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok leader
        time tr node).recv =
        some ((ctx.unseal_ (priv.decode msg).get! ()).get!.1,
            (priv.decode msg).get!)) := by
  unfold AbstractPreprepare.nextNodeLocal
  unfold AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte]
  split
  next hm =>
    split
    next d ctx l msg sigs hb he =>
      right
      unfold AbstractPreprepare.MessageTransitionOk at hm
      simp only [hb] at hm
      rw [hb] at he
      simp only [he] at hm
      refine ⟨?_, d, ctx, l, msg, sigs, hb, by rw [hb]; exact he, hm, rfl⟩
      have := hm.2.2.2.2.1
      cases hr : node.recv <;> simp_all
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem nextExtra_local_c {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hr : ¬ AbstractEphemeralVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q))) :
    let ex' := (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').c
    (AllCommitDelivered nodes' → ex'.deadline = none) ∧
    (ex'.deadline.isSome → (computeCommitSend nodes').isSome ∧
      UnanimousCommit nodes' (computeCommitSend nodes').get! ∧
      ((st.extra.c.deadline.isSome ∧ ex'.deadline.get! =
        st.extra.c.deadline.get!) ∨ (st.time ≤ ex'.deadline.get! ∧
          (ex'.deadline.get! ≤ st.time + st.delay + st.delay + 2 ∨
          (st.extra.c.deadline.isSome ∧ ex'.deadline.get! ≤
              st.extra.c.deadline.get!))))) ∧
    ex'.params = st.extra.c.params := by
  intro ex'
  have hex : ex' = _ := congrArg JoinProgram3.X3.c
    (nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd)
  clear_value ex'
  subst hex
  dsimp only
  obtain ⟨b, e⟩ := vote_nextExtra_facts pcall.c.certx st.stable st.time st.delay
    st.extra.c _ _
    _ (decide (AllCommitDelivered nodes')) _ tr.abs.c (decide_eq_false hr)
  refine ⟨fun hd => b (decide_eq_true hd), fun hs => ?_, rfl⟩
  obtain ⟨e1, e2⟩ := e hs
  split at e1
  · rename_i hh; exact ⟨hh.1, hh.2, e2⟩
  · simp at e1

theorem vote_nextNodeLocal_recv_accept {Private Message Nonce : Type}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr)
    (d : Nat) (ctx : EphemeralVoteAPI.Context) (cr : Time) (src : NodeID)
    (lmsg : EnumeratedNetwork.Message) (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (hacc : AbstractEphemeralVote.AcceptCertificateHelper codec
      (EphemeralBroadcastAPI.checkViewProof ctx.unseal_) vv ex.priv send
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src)) (hcert :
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
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
      tr node).recv = some (cert, vote.val) := by
  intro sigs vote cert
  have hw : ¬ AbstractEphemeralVote.InterruptWakeOk node tr := by
    unfold AbstractEphemeralVote.InterruptWakeOk; rw [hb]; simp
  have hs : ¬ AbstractEphemeralVote.InterruptSendOk node tr := by
    unfold AbstractEphemeralVote.InterruptSendOk; rw [hb]; simp
  have hm : AbstractEphemeralVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractEphemeralVote.MessageVoteDormantOk; rw [hb]
    exact hacc.2.1
  have hr : AbstractEphemeralVote.MessageVoteReceiveOk vv crypto codec send ex
      size node tr := by
    unfold AbstractEphemeralVote.MessageVoteReceiveOk; rw [hb]
    exact hacc
  rw [AbstractEphemeralVote.nextNodeLocal]
  unfold AbstractEphemeralVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, hm, ↓reduceIte]
  split
  next d' ctx' cr' src' lmsg' ps' msg sigs hb' he =>
    rw [hb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq,
        EnumeratedNetwork.LocalTransition.message.injEq] at hb'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb'
    rw [hb] at he
    simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    dsimp only
    rw [ite_eq_left ⟨hr, hcert⟩]
  next hn =>
    exfalso
    exact hn d ctx cr src lmsg ps lmsg (EnumeratedNetwork.signMessages crypto ps src) hb
        (by rw [hb]; rfl)

theorem vote_nextNodeLocal_send_fresh {Private Message Nonce : Type}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr)
    (v : ViewValue) (h0 : node.send = none)
    (h : (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
        tr node).send = some v) :
    ∃ d ctx pf, tr.base = .local_ d ctx .interrupt ∧
      ctx.interrupt () = .send v pf := by
  rw [AbstractEphemeralVote.nextNodeLocal] at h
  unfold AbstractEphemeralVote.nextNodeActive at h
  simp only [hnr, ↓reduceIte] at h
  by_cases hw : AbstractEphemeralVote.InterruptWakeOk node tr
  · simp only [hw, ↓reduceIte] at h
    split at h
    · split at h <;> simp_all
    · simp_all
  by_cases hs : AbstractEphemeralVote.InterruptSendOk node tr
  · simp only [hw, hs, ↓reduceIte] at h
    split at h
    next d ctx l hb =>
      split at h
      next v' pf heq =>
        simp only [Option.some.injEq] at h
        subst h
        unfold AbstractEphemeralVote.InterruptSendOk at hs
        rw [hb] at hs
        obtain ⟨hl, -, -⟩ := hs
        cases l with
        | interrupt => exact ⟨d, ctx, pf, hb, heq⟩
        | _ => exact hl.elim
      · simp_all
    · simp_all
  simp only [hw, hs, ↓reduceIte] at h
  split at h
  · split at h
    · simp_all
    · simp_all
  · simp_all

theorem commitInterruptHelper_send_full (q : Query)
    (c : EphemeralBroadcastAPI.Context) (evt : Event) (v : ViewValue)
    (pf : ViewProof)
    (h : EphemeralBroadcastImplementation.commitInterruptHelper q c
        evt = .send v pf) : (q.p.nowSendableMessage
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)).isSome ∧
    v = (q.p.nowSendableMessage
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)).get!.1 ∧
    pf = (q.p.nowSendableMessage
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)).get!.2.1 ∧
    ¬ c.checkTimedOut () := by
  unfold EphemeralBroadcastImplementation.commitInterruptHelper at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4 h5
  · exact absurd h (interruptWake_not_send _ _ _ _)
  · simp only [EphemeralVoteAPI.InterruptR.send.injEq] at h
    refine ⟨h5, h.1.symm, h.2.symm, ?_⟩
    simpa using h3

theorem commitInterruptHelper_message (q : Query)
    (c : EphemeralBroadcastAPI.Context)
    (msg : Runtime.Message) (sigs : List Signature) (s : ViewValue × ViewProof ×
      ValueCertificate) (h1 : q.p.nowEnterView c.unseal_ = none)
    (h2 : q.pp.nowSendableMessage c.unseal_ () = none)
    (h3 : ¬ c.checkTimedOut ())
    (h4 : q.p.nowSendableMessage
        (EphemeralBroadcastAPI.checkViewProof c.unseal_) = some s) :
    EphemeralBroadcastImplementation.commitInterruptHelper q c
      (.message msg sigs) = .send s.1 s.2.1 := by
  unfold EphemeralBroadcastImplementation.commitInterruptHelper
  simp [h1, h2, h3, h4]

theorem vote_nextNodeLocal_send_interrupt {Private Message Nonce : Type}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr)
    (d : Nat) (ctx : EphemeralVoteAPI.Context) (v : ViewValue) (pf : ViewProof)
    (hb : tr.base = .local_ d ctx .interrupt)
    (hi : ctx.interrupt () = .send v pf) (h0 : node.send = none) :
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time tr
        node).send = some v := by
  have hw : ¬ AbstractEphemeralVote.InterruptWakeOk node tr := by
    unfold AbstractEphemeralVote.InterruptWakeOk; rw [hb]; simp [hi]
  have hs : AbstractEphemeralVote.InterruptSendOk node tr := by
    unfold AbstractEphemeralVote.InterruptSendOk; rw [hb]; simp [hi, h0]
  rw [AbstractEphemeralVote.nextNodeLocal]
  unfold AbstractEphemeralVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, ↓reduceIte]
  split
  next d' ctx' l' hb' =>
    rw [hb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
    obtain ⟨rfl, rfl, rfl⟩ := hb'
    simp [hi]
  · rename_i hn; rw [hb] at hn; simp at hn

theorem decode1_preprepare {M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (msg : Runtime.Message)
    (h : ((AbstractProtocol3.codec1 codec).dec msg).isSome) :
    ∃ m, codec.dec msg = some (.preprepare m) := by
  revert h
  show (AbstractProtocol3.decode1 codec.dec msg).isSome → _
  unfold AbstractProtocol3.decode1
  rcases codec.dec msg with _ | (m | m | m) <;> simp

theorem decode2_prepare {M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (msg : Runtime.Message)
    (h : ((AbstractProtocol3.codec2 codec).dec msg).isSome) :
    ∃ m, codec.dec msg = some (.prepare m) := by
  revert h
  show (AbstractProtocol3.decode2 codec.dec msg).isSome → _
  unfold AbstractProtocol3.decode2
  rcases codec.dec msg with _ | (m | m | m) <;> simp

theorem decode3_commit {M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (msg : Runtime.Message)
    (h : ((AbstractProtocol3.codec3 codec).dec msg).isSome) :
    ∃ m, codec.dec msg = some (.commit m) := by
  revert h
  show (AbstractProtocol3.decode3 codec.dec msg).isSome → _
  unfold AbstractProtocol3.decode3
  rcases codec.dec msg with _ | (m | m | m) <;> simp

theorem lockstep_prepare {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3)
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce)) (m : M2)
    (h : codec.dec msg = some (.prepare m)) :
    AbstractProtocol3.lockstep1 codec (.local_ d ctx (.message cr src msg ps)) =
      .local_ d ctx.pp .interrupt ∧
    AbstractProtocol3.lockstep2 codec (.local_ d ctx (.message cr src msg ps)) =
      .local_ d ctx.p (.message cr src msg ps) ∧
    AbstractProtocol3.lockstep3 codec (.local_ d ctx (.message cr src msg ps)) =
      .local_ d ctx.c .interrupt := by
  simp [AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, h]

theorem lockstep_commit {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3)
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce)) (m : M3)
    (h : codec.dec msg = some (.commit m)) :
    AbstractProtocol3.lockstep1 codec (.local_ d ctx (.message cr src msg ps)) =
      .local_ d ctx.pp .interrupt ∧
    AbstractProtocol3.lockstep2 codec (.local_ d ctx (.message cr src msg ps)) =
      .local_ d ctx.p .interrupt ∧
    AbstractProtocol3.lockstep3 codec (.local_ d ctx (.message cr src msg ps)) =
      .local_ d ctx.c (.message cr src msg ps) := by
  simp [AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, h]

theorem lockstep_preprepare {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3)
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce)) (m : M1)
    (h : codec.dec msg = some (.preprepare m)) :
    AbstractProtocol3.lockstep1 codec (.local_ d ctx (.message cr src msg ps)) =
      .local_ d ctx.pp (.message cr src msg ps) ∧
    AbstractProtocol3.lockstep2 codec (.local_ d ctx (.message cr src msg ps)) =
      .local_ d ctx.p .interrupt ∧
    AbstractProtocol3.lockstep3 codec (.local_ d ctx (.message cr src msg ps)) =
      .local_ d ctx.c .interrupt := by
  simp [AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, h]

theorem queryOk_dest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce) (h :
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
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (hb : tr.base = .local_ d c l)
      (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    ∃ q, qy = some q ∧
      AbstractPreprepare.QueryValidHelper (AbstractProtocol3.codec1 codec)
        (pcall0.pp (AbstractProtocol3.codec1 codec))
          (AbstractProtocol3.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.pp ∧
      AbstractEphemeralVote.QueryValidHelper
        (pcall0.p (AbstractProtocol3.codec2 codec))
        (AbstractProtocol3.codec2 codec) (AbstractProtocol3.state2 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.p ∧
      AbstractEphemeralVote.QueryValidHelper
        (pcall0.c (AbstractProtocol3.codec3 codec))
        (AbstractProtocol3.codec3 codec) (AbstractProtocol3.state3 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.c := by
  obtain ⟨q, hq, hok⟩ :=
      (queryValidity_local crypto codec _ st tr.base qy d c l hb h).1 hd
  exact ⟨q, hq, hok.1, hok.2.1.1, hok.2.2.1⟩

theorem nodes2_get (nodes : List (Option Node)) (d : Nat) :
    (AbstractProtocol3.nodes2 nodes)[d]!.get! = nodes[d]!.get!.p := by
  rw [getElem!_nodes2]; cases nodes[d]! <;> rfl

theorem nodes3_get (nodes : List (Option Node)) (d : Nat) :
    (AbstractProtocol3.nodes3 nodes)[d]!.get! = nodes[d]!.get!.c := by
  rw [getElem!_nodes3]; cases nodes[d]! <;> rfl

theorem nodes1_get (nodes : List (Option Node)) (d : Nat) :
    (AbstractProtocol3.nodes1 nodes)[d]!.get! = nodes[d]!.get!.pp := by
  rw [getElem!_nodes1]; cases nodes[d]! <;> rfl

theorem qv2_send {M1 M2 M3 P1 P2 P3 : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : State P1 P2 P3) (d : Nat) (evt : Event) (q : Query)
    (hq2 : AbstractEphemeralVote.QueryValidHelper
        (pcall0.p (AbstractProtocol3.codec2 codec))
        (AbstractProtocol3.codec2 codec)
        (AbstractProtocol3.state2 st) d evt q.p)
        (hpr : ¬ st.nodes[d]!.get!.p.retired = true) :
    AbstractEphemeralVote.NowSendableMessageOk
      (pcall0.p (AbstractProtocol3.codec2 codec))
      (AbstractProtocol3.codec2 codec) (AbstractProtocol3.state2 st).nodes
      (AbstractProtocol3.state2 st).extra.priv d evt q.p.nowSendableMessage :=
  AbstractEphemeralVote.queryValid_sendable_old hq2 (fun ⟨_, _, h⟩ => hpr (by
    have := nodes2_get st.nodes d
    simp only [AbstractProtocol3.state2] at h
    rw [this] at h; exact h))

theorem commit_sendFresh_dest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hnr : ¬ AbstractEphemeralVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)))
    (hpr : ¬ st.nodes[d]!.get!.p.retired = true)
    (hq2 : AbstractEphemeralVote.QueryValidHelper
        (pcall0.p (AbstractProtocol3.codec2 codec))
        (AbstractProtocol3.codec2 codec) (AbstractProtocol3.state2 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.p)
    (v : ViewValue) (h0 : st.nodes[d]!.get!.c.send = none)
    (h : (AbstractEphemeralVote.nextNodeLocal (applyCodec pcall0 codec).c crypto
      (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes) st.extra.c
        st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.c).send = some v) :
    ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs ∧
      AbstractEphemeralVote.AcceptCertificateHelper
        (AbstractProtocol3.codec2 codec)
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)
        (pcall0.p (AbstractProtocol3.codec2 codec))
        st.extra.p.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.p d msg sigs ∧
      v = (computePrepareSend st.nodes).get! ∧ ¬ c.checkTimedOut () := by
  obtain ⟨d', ctx3, pf, hb3, hint⟩ :=
      vote_nextNodeLocal_send_fresh _ _ _ _ _ _ _ _ _ hnr v h0 h
  rw [transition3_local crypto codec tr ctx0 q d c l hb] at hb3
  obtain ⟨l', hl', -⟩ :=
    lockstep3_local codec d (EphemeralBroadcastImplementation.context codec
    (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
  simp only [hl', EnumeratedNetwork.Transition.local_.injEq] at hb3
  obtain ⟨-, rfl, -⟩ := hb3
  obtain ⟨hs, hv, -, hto⟩ := commitInterruptHelper_send_full q c _ v pf hint
  have hp := (AbstractEphemeralVote.nowSendableMessageOkAt_old.1
      (qv2_send pcall0 codec st d _ q hq2 hpr
      (EphemeralBroadcastAPI.checkViewProof c.unseal_)))
  have hacc := (hp.1.mp hs).2.2
  have hval := (hp.2 hs).1
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt at hacc ⊢
  cases evt with
  | message msg sigs =>
    refine ⟨msg, sigs, rfl, ?_, ?_, hto⟩
    · have := hacc
      simp only [AbstractProtocol3.state2, nodes2_get, computeSend_nodes2]
          at this
      rw [← AbstractProtocol3.nodes2_spec] at this
      exact this
    · rw [hv, hval]
      simp only [AbstractProtocol3.state2, computeSend_nodes2]
  | _ => exact hacc.elim

theorem prepare_receive_dest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hnr : ¬ AbstractEphemeralVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)))
    (hq2 : AbstractEphemeralVote.QueryValidHelper
        (pcall0.p (AbstractProtocol3.codec2 codec))
        (AbstractProtocol3.codec2 codec) (AbstractProtocol3.state2 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.p)
    (msg : Runtime.Message) (sigs : List Signature)
    (he : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs)
    (hacc : AbstractEphemeralVote.AcceptCertificateHelper
        (AbstractProtocol3.codec2 codec)
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)
        (pcall0.p (AbstractProtocol3.codec2 codec))
        st.extra.p.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.p d msg sigs) :
    ∃ cert,
      (AbstractEphemeralVote.nextNodeLocal (applyCodec pcall0 codec).p crypto
      (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes) st.extra.p
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.p).recv =
        some (cert, (computePrepareSend st.nodes).get!) := by
  cases l with
  | message cr src lmsg ps =>
    have he' := he
    rw [hb] at he'
    simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    obtain ⟨m, hm⟩ := decode2_prepare codec lmsg hacc.2.1.1
    have htr2 := transition2_local crypto codec tr ctx0 q d c _ hb
    rw [(lockstep_prepare codec d _ cr src lmsg ps m hm).2.1] at htr2
    have hnc :=
      hq2.2.2.2.2.2.2.2.2.2.1 d lmsg (EnumeratedNetwork.signMessages crypto ps src)
      hacc.2.1.2.2.1 hacc.2.2.2.2.1
    have := vote_nextNodeLocal_recv_accept (applyCodec pcall0 codec).p crypto
      (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes) st.extra.p
        st.nodes.length
      st.time (transition2 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.p
        hnr d _ cr src lmsg ps
      (by rw [htr2]) hacc hnc
    dsimp only at this
    rw [this, ← hacc.2.2.2.2.2]
    exact ⟨_, rfl⟩
  | _ =>
    rw [hb] at he
    simp [EnumeratedNetwork.transitionEvent] at he

theorem commit_send_dest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hnr : ¬ AbstractEphemeralVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)))
    (hpr : ¬ st.nodes[d]!.get!.p.retired = true)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hq1 : AbstractPreprepare.QueryValidHelper (AbstractProtocol3.codec1 codec)
        (pcall0.pp (AbstractProtocol3.codec1 codec))
        (AbstractProtocol3.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.pp)
    (hq2 : AbstractEphemeralVote.QueryValidHelper
        (pcall0.p (AbstractProtocol3.codec2 codec))
        (AbstractProtocol3.codec2 codec) (AbstractProtocol3.state2 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.p)
    (msg : Runtime.Message) (sigs : List Signature)
    (he : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs)
    (hacc : AbstractEphemeralVote.AcceptCertificateHelper
        (AbstractProtocol3.codec2 codec)
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)
        (pcall0.p (AbstractProtocol3.codec2 codec))
        st.extra.p.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.p d msg sigs)
    (hto : ¬ c.checkTimedOut ()) (h0 : st.nodes[d]!.get!.c.send = none) :
    (AbstractEphemeralVote.nextNodeLocal (applyCodec pcall0 codec).c crypto
      (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes) st.extra.c
        st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.c).send =
        some (computePrepareSend st.nodes).get! := by
  cases l with
  | message cr src lmsg ps =>
    have he' := he
    rw [hb] at he'
    simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    obtain ⟨m, hm⟩ := decode2_prepare codec lmsg hacc.2.1.1
    have htr3 := transition3_local crypto codec tr ctx0 q d c _ hb
    rw [(lockstep_prepare codec d _ cr src lmsg ps m hm).2.2] at htr3
    have hp := (AbstractEphemeralVote.nowSendableMessageOkAt_old.1
        (qv2_send pcall0 codec st d _ q hq2 hpr
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)))
    have hnodes2 : (AbstractProtocol3.state2 st).nodes[d]!.get! =
        st.nodes[d]!.get!.p := nodes2_get st.nodes d
    have hvalid2 : d < (AbstractProtocol3.state2 st).nodes.length ∧
        (AbstractProtocol3.state2 st).nodes[d]!.isSome := by
      refine
          ⟨by simpa [AbstractProtocol3.state2, ← AbstractProtocol3.nodes2_spec]
               using hd.1, ?_⟩
      simp only [AbstractProtocol3.state2, getElem!_nodes2]; simpa using hd.2
    have hs : (q.p.nowSendableMessage
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)).isSome := by
      apply hp.1.mpr
      refine ⟨hvalid2.1, hvalid2.2, ?_⟩
      rw [he]
      simp only [AbstractProtocol3.state2, nodes2_get, computeSend_nodes2]
      rw [← AbstractProtocol3.nodes2_spec]
      exact hacc
    have hval := (hp.2 hs).1
    simp only [AbstractProtocol3.state2, computeSend_nodes2] at hval
    have hview : q.p.nowEnterView c.unseal_ = none := by
      have hv :=
          (AbstractEphemeralVote.nowEnterViewOkAt_old.1 (hq2.2.1 c.unseal_)).1
      cases hx : q.p.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        have := (hv.mp (by simp [hx])).2.2.1
        rw [hnodes2] at this
        have h3 := hacc.2.2.1
        cases hvp : st.nodes[d]!.get!.p.vproof <;> simp_all
    have hpp : q.pp.nowSendableMessage c.unseal_ () = none := by
      have hv := (AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1
      cases hx : q.pp.nowSendableMessage c.unseal_ () with
      | none => rfl
      | some _ =>
        have := (hv.mp (by simp [hx])).2.2
        rw [he] at this
        obtain ⟨m', hm'⟩ := decode1_preprepare codec lmsg this.1
        rw [hm] at hm'; cases hm'
    obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hs
    have hint := commitInterruptHelper_message q c lmsg
      (EnumeratedNetwork.signMessages crypto ps src) s hview hpp hto hsx
    have hint' : EphemeralBroadcastImplementation.commitInterruptHelper q c
        (.message lmsg (EnumeratedNetwork.signMessages crypto ps src)) =
        (EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).c.interrupt () := by
      rw [he]; rfl
    have := vote_nextNodeLocal_send_interrupt (applyCodec pcall0 codec).c crypto
      (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes) st.extra.c
        st.nodes.length
      st.time (transition3 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.c
        hnr d _ s.1 s.2.1
      (by rw [htr3]) (hint' ▸ hint) h0
    rw [this, ← hval, hsx]
    rfl
  | _ =>
    rw [hb] at he
    simp [EnumeratedNetwork.transitionEvent] at he

theorem vote_nextNodeLocal_recv_fresh {Private Message Nonce : Type}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr) (h0 : node.recv = none)
    (h : (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
        tr node).recv.isSome) :
    ∃ d ctx cr src lmsg ps, tr.base = .local_ d ctx (.message cr src lmsg ps) ∧
      AbstractEphemeralVote.AcceptCertificateHelper codec
        (EphemeralBroadcastAPI.checkViewProof ctx.unseal_) vv ex.priv send
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps src) := by
  rcases vote_nextNodeLocal_recv_char vv crypto codec send ex size time
      tr node hnr with
    h' | ⟨-, d, ctx, cr, src, lmsg, ps, hb, hacc, -⟩
  · rw [h', h0] at h; cases h
  · exact ⟨d, ctx, cr, src, lmsg, ps, hb, hacc⟩

theorem lockstep2_message_inv {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3)
    (l : EnumeratedNetwork.LocalTransition Nonce) (d' : Nat) (ctx' : C2)
    (cr : Time) (src : NodeID) (m : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (h : AbstractProtocol3.lockstep2 codec (.local_ d ctx l) = .local_ d' ctx'
        (.message cr src m ps)) :
    d' = d ∧ ctx' = ctx.p ∧ l = .message cr src m ps := by
  unfold AbstractProtocol3.lockstep2 at h
  cases l with
  | message => dsimp only at h; split_ifs at h <;> simp_all
  | _ => simp_all

theorem prepare_receive_fresh_dest {M1 M2 M3 P1 P2 P3 Nonce : Type} {hash : Runtime.Hasher}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hnr : ¬ AbstractEphemeralVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)))
    (hs : AbstractEphemeralVote.ContextStepOk hash st.nodes[d]!.get!.p
      (transition2 crypto codec tr ctx0 (some q)))
    (h0 : st.nodes[d]!.get!.p.recv = none)
    (h : (AbstractEphemeralVote.nextNodeLocal (applyCodec pcall0 codec).p crypto
      (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes) st.extra.p
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.p).recv.isSome) :
    ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs ∧
      AbstractEphemeralVote.AcceptCertificateHelper
        (AbstractProtocol3.codec2 codec)
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)
        (pcall0.p (AbstractProtocol3.codec2 codec))
        st.extra.p.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.p d msg sigs := by
  obtain ⟨d', ctx', cr, src, lmsg, ps, hb2, hacc⟩ :=
    vote_nextNodeLocal_recv_fresh _ _ _ _ _ _ _ _ _ hnr h0 h
  rw [transition2_local crypto codec tr ctx0 q d c l hb] at hb2
  obtain ⟨rfl, rfl, rfl⟩ :=
      lockstep2_message_inv codec d _ l d' ctx' cr src lmsg ps hb2
  refine ⟨lmsg, EnumeratedNetwork.signMessages crypto ps src, by rw [hb]; rfl, hacc⟩

theorem vote_nextExtra_deadline_some {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractEphemeralVote.ExtraState Private)
    (perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring : Bool)
    (tr : AbstractEphemeralVote.ExtraTransition Private) (hr : retiring = false)
    (hps : (AbstractEphemeralVote.nextExtra certx stable time delay ex
      perturb send send' delivered' retiring tr).pstable = true)
    (hs' : send'.isSome) (hd : delivered' = false)
    (hor : (send.isSome ∧ ex.deadline.isSome) ∨ send.isNone) :
    (AbstractEphemeralVote.nextExtra certx stable time delay ex
      perturb send send' delivered' retiring tr).deadline.isSome := by
  have heq : (AbstractEphemeralVote.nextExtra certx stable time delay ex
      perturb send send' delivered' retiring tr).deadline =
      if retiring then (if tr.deadline = ex.deadline then tr.deadline else none)
      else if send'.isNone then none
      else AbstractEphemeralVote.nextDeadline
        (AbstractEphemeralVote.nextExtra certx stable time delay ex
          perturb send send' delivered' retiring tr).pstable time
            delay ex.deadline send
        (send.isNone && send'.isSome) delivered' tr := rfl
  rw [heq, hps, hr]
  have hn : send'.isNone = false := by cases send' <;> simp_all
  simp only [Bool.false_eq_true, ↓reduceIte, hn]
  unfold AbstractEphemeralVote.nextDeadline
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  rcases hor with ⟨h1, h2⟩ | h1
  · simp [h1, h2]
  · have : send.isSome = false := by cases send <;> simp_all
    simp [this, h1, hs']

section VV
variable {Private Message Nonce : Type}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)

theorem vote_nextNodeLocal_vproof_keep
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr) (h : node.vproof.isSome) :
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof = node.vproof := by
  have hw : ¬ AbstractEphemeralVote.InterruptWakeOk node tr := by
    unfold AbstractEphemeralVote.InterruptWakeOk
    split
    · rintro ⟨-, h2, -⟩; cases hv : node.vproof <;> simp_all
    · exact id
  rw [AbstractEphemeralVote.nextNodeLocal]
  unfold AbstractEphemeralVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, ↓reduceIte]
  split
  · split
    · split
      · simp
      · rfl
    · rfl
  · split
    · split
      · dsimp only
      · rfl
    · rfl

theorem vote_nextNodeLocal_vproof_interrupt
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr)
    (d : Nat) (ctx : EphemeralVoteAPI.Context)
    (hb : tr.base = .local_ d ctx .interrupt)
    (hns : ∀ v pf, ctx.interrupt () ≠ .send v pf) (h0 : node.vproof = none) :
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof =
      match ctx.interrupt () with
      | .wake pf v o => some (pf, v, o)
      | _ => none := by
  rw [AbstractEphemeralVote.nextNodeLocal]
  unfold AbstractEphemeralVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  have hs : ¬ AbstractEphemeralVote.InterruptSendOk node tr := by
    unfold AbstractEphemeralVote.InterruptSendOk; rw [hb]
    rintro ⟨-, -, h3⟩
    split at h3
    · rename_i v pf heq; exact hns v pf heq
    · exact h3
  have hm : ¬ AbstractEphemeralVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractEphemeralVote.MessageVoteDormantOk; rw [hb]; simp
        [EnumeratedNetwork.transitionEvent]
  by_cases hw : AbstractEphemeralVote.InterruptWakeOk node tr
  · simp only [hw, ↓reduceIte]
    split
    next d' ctx' l' hb' =>
      rw [hb] at hb'; simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
      obtain ⟨rfl, rfl, rfl⟩ := hb'
      split <;> simp_all
    · rename_i hn; rw [hb] at hn; simp at hn
  · simp only [hw, hs, hm, ↓reduceIte]
    have : ¬ ∃ pf v o, ctx.interrupt () = .wake pf v o := by
      rintro ⟨pf, v, o, he⟩
      apply hw
      unfold AbstractEphemeralVote.InterruptWakeOk; rw [hb]; simp [he, h0]
    split
    · rename_i pf v o he; exact absurd ⟨pf, v, o, he⟩ this
    · exact h0

theorem vote_nextNodeLocal_vproof_send
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr)
    (d : Nat) (ctx : EphemeralVoteAPI.Context) (v : ViewValue) (pf : ViewProof)
    (hb : tr.base = .local_ d ctx .interrupt)
    (hi : ctx.interrupt () = .send v pf)
    (hs0 : node.send = none) (h0 : node.vproof = none)
    (hu : (ctx.unseal_ pf ()).isSome) :
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof =
      some (pf, (ctx.unseal_ pf ()).get!.1, (ctx.unseal_ pf ()).get!.2) := by
  have hw : ¬ AbstractEphemeralVote.InterruptWakeOk node tr := by
    unfold AbstractEphemeralVote.InterruptWakeOk; rw [hb]; simp [hi]
  have hs : AbstractEphemeralVote.InterruptSendOk node tr := by
    unfold AbstractEphemeralVote.InterruptSendOk; rw [hb]; simp [hi, hs0]
  rw [AbstractEphemeralVote.nextNodeLocal]
  unfold AbstractEphemeralVote.nextNodeActive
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
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr)
    (d : Nat) (ctx : EphemeralVoteAPI.Context)
    (t : Time) (hb : tr.base = .local_ d ctx (.timeout t)) :
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof = node.vproof := by
  have hw : ¬ AbstractEphemeralVote.InterruptWakeOk node tr := by
    unfold AbstractEphemeralVote.InterruptWakeOk; rw [hb]; simp
  have hs : ¬ AbstractEphemeralVote.InterruptSendOk node tr := by
    unfold AbstractEphemeralVote.InterruptSendOk; rw [hb]; simp
  have hm : ¬ AbstractEphemeralVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractEphemeralVote.MessageVoteDormantOk; rw [hb]; simp
        [EnumeratedNetwork.transitionEvent]
  rw [AbstractEphemeralVote.nextNodeLocal]
  unfold AbstractEphemeralVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, hm, ↓reduceIte]

theorem vote_nextNodeLocal_vproof_msg_reject
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr)
    (d : Nat) (ctx : EphemeralVoteAPI.Context)
    (cr : Time) (src : NodeID) (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (hn : ¬ AbstractEphemeralVote.AcceptVoteHelper codec
      (EphemeralBroadcastAPI.checkViewProof ctx.unseal_) vv ex.priv
        size node d lmsg (EnumeratedNetwork.signMessages crypto ps src)) :
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof = node.vproof := by
  have hw : ¬ AbstractEphemeralVote.InterruptWakeOk node tr := by
    unfold AbstractEphemeralVote.InterruptWakeOk; rw [hb]; simp
  have hs : ¬ AbstractEphemeralVote.InterruptSendOk node tr := by
    unfold AbstractEphemeralVote.InterruptSendOk; rw [hb]; simp
  have hm : ¬ AbstractEphemeralVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractEphemeralVote.MessageVoteDormantOk; rw [hb]; exact hn
  rw [AbstractEphemeralVote.nextNodeLocal]
  unfold AbstractEphemeralVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, hm, ↓reduceIte]

theorem vote_nextNodeLocal_vproof_msg_accept
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr)
    (d : Nat) (ctx : EphemeralVoteAPI.Context)
    (cr : Time) (src : NodeID) (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (ha : AbstractEphemeralVote.AcceptVoteHelper codec
      (EphemeralBroadcastAPI.checkViewProof ctx.unseal_) vv ex.priv
        size node d lmsg
      (EnumeratedNetwork.signMessages crypto ps src)) (h0 : node.vproof = none)
    (hu : (ctx.unseal_
      (vv.decode lmsg (EnumeratedNetwork.signMessages crypto ps src)).get!.proof.get!
      ()).isSome) :
    let pf :=
      (vv.decode lmsg (EnumeratedNetwork.signMessages crypto ps src)).get!.proof.get!
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
      tr node).vproof =
      some (pf, (ctx.unseal_ pf ()).get!.1, (ctx.unseal_ pf ()).get!.2) := by
  intro pf
  have hw : ¬ AbstractEphemeralVote.InterruptWakeOk node tr := by
    unfold AbstractEphemeralVote.InterruptWakeOk; rw [hb]; simp
  have hs : ¬ AbstractEphemeralVote.InterruptSendOk node tr := by
    unfold AbstractEphemeralVote.InterruptSendOk; rw [hb]; simp
  have hm : AbstractEphemeralVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractEphemeralVote.MessageVoteDormantOk; rw [hb]; exact ha
  have hp := (ha.2.2.2.2 (by simp [h0])).1
  rw [AbstractEphemeralVote.nextNodeLocal]
  unfold AbstractEphemeralVote.nextNodeActive
  simp only [hnr, ↓reduceIte]
  simp only [hw, hs, hm, ↓reduceIte]
  split
  next d' ctx' cr' src' lmsg' ps' msg sigs hb' he =>
    rw [hb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq,
        EnumeratedNetwork.LocalTransition.message.injEq] at hb'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb'
    rw [hb] at he
    simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp [h0, hp, hu, pf]
  next hn =>
    exact (hn d ctx cr src lmsg ps lmsg (EnumeratedNetwork.signMessages crypto ps src) hb
      (by rw [hb]; rfl)).elim

end VV

section Dest
variable {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)

theorem pp_send_spec
    (hq1 : AbstractPreprepare.QueryValidHelper (AbstractProtocol3.codec1 codec)
        (pcall0.pp (AbstractProtocol3.codec1 codec))
        (AbstractProtocol3.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.pp)
    (hs : (q.pp.nowSendableMessage c.unseal_ ()).isSome) :
    ∃ msg sigs m, EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs ∧
      codec.dec msg = some (.preprepare m) ∧
      (c.unseal_ ((pcall0.pp (AbstractProtocol3.codec1 codec)).decode msg).get!
          ()).isSome ∧ (q.pp.nowSendableMessage c.unseal_ ()).get! = ((c.unseal_
         ((pcall0.pp (AbstractProtocol3.codec1 codec)).decode msg).get!
         ()).get!.1, (c.unseal_
             ((pcall0.pp (AbstractProtocol3.codec1 codec)).decode msg).get!
             ()).get!.2,
         ((pcall0.pp (AbstractProtocol3.codec1 codec)).decode msg).get!) := by
  have h := AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)
  have hacc := (h.1.mp hs).2.2
  have hget := h.2 hs
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt at hacc hget ⊢
  cases evt with
  | message msg sigs =>
    obtain ⟨m, hm⟩ := decode1_preprepare codec msg hacc.1
    exact ⟨msg, sigs, m, rfl, hm, hacc.2.2.2.1, hget⟩
  | _ => simp [AbstractPreprepare.AcceptMessage] at hacc

theorem p_view_spec (hq2 : AbstractEphemeralVote.QueryValidHelper
        (pcall0.p (AbstractProtocol3.codec2 codec))
        (AbstractProtocol3.codec2 codec) (AbstractProtocol3.state2 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.p) :
    (q.p.nowEnterView c.unseal_).isSome ↔
      (d < st.nodes.length ∧ st.nodes[d]!.isSome ∧
        st.nodes[d]!.get!.p.vproof.isNone ∧
        match EnumeratedNetwork.transitionEvent crypto tr.base with
        | .message msg sigs => AbstractEphemeralVote.AcceptVoteHelper
            (AbstractProtocol3.codec2 codec)
            (EphemeralBroadcastAPI.checkViewProof c.unseal_)
              (pcall0.p (AbstractProtocol3.codec2 codec))
            st.extra.p.priv st.nodes.length st.nodes[d]!.get!.p d msg sigs
        | _ => False) := by
  have h := (AbstractEphemeralVote.nowEnterViewOkAt_old.1 (hq2.2.1 c.unseal_)).1
  rw [h]
  simp only [AbstractProtocol3.state2, nodes2_get]
  simp only [← AbstractProtocol3.nodes2_spec, getElem!_nodes2,
      Option.isSome_map]
  exact Iff.rfl

theorem c_view_spec (hq3 : AbstractEphemeralVote.QueryValidHelper
        (pcall0.c (AbstractProtocol3.codec3 codec))
        (AbstractProtocol3.codec3 codec) (AbstractProtocol3.state3 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.c) :
    (q.c.nowEnterView c.unseal_).isSome ↔
      (d < st.nodes.length ∧ st.nodes[d]!.isSome ∧
        st.nodes[d]!.get!.c.vproof.isNone ∧
        match EnumeratedNetwork.transitionEvent crypto tr.base with
        | .message msg sigs => AbstractEphemeralVote.AcceptVoteHelper
            (AbstractProtocol3.codec3 codec)
            (EphemeralBroadcastAPI.checkViewProof c.unseal_)
              (pcall0.c (AbstractProtocol3.codec3 codec))
            st.extra.c.priv st.nodes.length st.nodes[d]!.get!.c d msg sigs
        | _ => False) := by
  have h := (AbstractEphemeralVote.nowEnterViewOkAt_old.1 (hq3.2.1 c.unseal_)).1
  rw [h]
  simp only [AbstractProtocol3.state3, nodes3_get]
  simp only [← AbstractProtocol3.nodes3_spec, getElem!_nodes3,
      Option.isSome_map]
  exact Iff.rfl

theorem v_proof_sync_dest (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hq1 : AbstractPreprepare.QueryValidHelper (AbstractProtocol3.codec1 codec)
        (pcall0.pp (AbstractProtocol3.codec1 codec))
        (AbstractProtocol3.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.pp)
    (hq2 : AbstractEphemeralVote.QueryValidHelper
        (pcall0.p (AbstractProtocol3.codec2 codec))
        (AbstractProtocol3.codec2 codec) (AbstractProtocol3.state2 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.p)
    (hq3 : AbstractEphemeralVote.QueryValidHelper
        (pcall0.c (AbstractProtocol3.codec3 codec))
        (AbstractProtocol3.codec3 codec) (AbstractProtocol3.state3 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.c)
    (h0p : st.nodes[d]!.get!.p.vproof = none)
    (h0c : st.nodes[d]!.get!.c.vproof = none)
    (hps0 : st.nodes[d]!.get!.p.send = none)
    (hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)))
    (hnr3 : ¬ AbstractEphemeralVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)))
    (hpr : ¬ st.nodes[d]!.get!.p.retired = true) :
    (AbstractEphemeralVote.nextNodeLocal (applyCodec pcall0 codec).p crypto
      (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes) st.extra.p
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.p).vproof =
    (AbstractEphemeralVote.nextNodeLocal (applyCodec pcall0 codec).c crypto
      (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes) st.extra.c
        st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.c).vproof := by
  have htr2 := transition2_local crypto codec tr ctx0 q d c l hb
  have htr3 := transition3_local crypto codec tr ctx0 q d c l hb
  have hpsend :
      q.p.nowSendableMessage (EphemeralBroadcastAPI.checkViewProof c.unseal_) =
      none := by
    have h := ((AbstractEphemeralVote.nowSendableMessageOkAt_old.1
        (qv2_send pcall0 codec st d _ q hq2 hpr
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)))).1
    cases hx : q.p.nowSendableMessage
        (EphemeralBroadcastAPI.checkViewProof c.unseal_) with
    | none => rfl
    | some _ =>
      have := (h.mp (by simp [hx])).2.2
      generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt at this
      cases evt with
      | message msg sigs =>
        have := this.2.2.1
        simp only [AbstractProtocol3.state2, nodes2_get, h0p] at this
        simp at this
      | _ => exact this.elim
  cases l with
  | timeout t =>
    have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
        (EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).p (.timeout t) := by
      rw [htr2]; rfl
    have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
        (EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).c (.timeout t) := by
      rw [htr3]; rfl
    rw [vote_nextNodeLocal_vproof_timeout _ _ _ _ _ _ _ _ _ hnr2 d _ t h2,
      vote_nextNodeLocal_vproof_timeout _ _ _ _ _ _ _ _ _ hnr3 d _
        t h3, h0p, h0c]
  | interrupt =>
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .interrupt := by rw [hb]; rfl
    have hpp : q.pp.nowSendableMessage c.unseal_ () = none := by
      cases hx : q.pp.nowSendableMessage c.unseal_ () with
      | none => rfl
      | some _ =>
        obtain ⟨msg, sigs, -, he', -⟩ :=
            pp_send_spec pcall0 crypto codec st tr q d c hq1 (by simp [hx])
        rw [he] at he'; cases he'
    have hcv : ∀ v pf, EphemeralBroadcastImplementation.prepareInterruptHelper
        q c .interrupt ≠ .send v pf := by
      intro v pf h
      have := (prepareInterruptHelper_send q c _ v pf h).1
      rw [hpp] at this; simp at this
    have heq :
        EphemeralBroadcastImplementation.prepareInterruptHelper q c .interrupt =
        EphemeralBroadcastImplementation.commitInterruptHelper q c
          .interrupt := by
      unfold EphemeralBroadcastImplementation.prepareInterruptHelper
        EphemeralBroadcastImplementation.commitInterruptHelper
      simp only [hpp, hpsend, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, Bool.false_and]
    have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.prepareContext q c .interrupt)
          .interrupt := by
      rw [htr2, he]; rfl
    have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.commitContext q c .interrupt)
          .interrupt := by
      rw [htr3, he]; rfl
    rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr2
      d _ h2 hcv h0p,
      vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr3 d _ h3
        (fun v pf h => hcv v pf (heq.trans h)) h0c]
    show (match EphemeralBroadcastImplementation.prepareInterruptHelper q c
        .interrupt with
      | .wake pf v o => some (pf, v, o) | _ => none) =
      (match EphemeralBroadcastImplementation.commitInterruptHelper q c
          .interrupt with
      | .wake pf v o => some (pf, v, o) | _ => none)
    rw [heq]
  | message cr src msg ps =>
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg (EnumeratedNetwork.signMessages crypto ps src) := by rw [hb]; rfl
    have hpv := p_view_spec pcall0 crypto codec st tr q d c hq2
    have hcv := c_view_spec pcall0 crypto codec st tr q d c hq3
    rw [he] at hpv hcv
    have hpvs :=
        (AbstractEphemeralVote.nowEnterViewOkAt_old.1 (hq2.2.1 c.unseal_)).2
    have hcvs :=
        (AbstractEphemeralVote.nowEnterViewOkAt_old.1 (hq3.2.1 c.unseal_)).2
    rw [he] at hpvs hcvs
    have hpview : (∀ m, codec.dec msg ≠ some (.prepare m)) →
        q.p.nowEnterView c.unseal_ = none := by
      intro hn
      cases hx : q.p.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        obtain ⟨m, hm⟩ :=
            decode2_prepare codec msg (hpv.mp (by simp [hx])).2.2.2.1
        exact absurd hm (hn m)
    have hcview : (∀ m, codec.dec msg ≠ some (.commit m)) →
        q.c.nowEnterView c.unseal_ = none := by
      intro hn
      cases hx : q.c.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        obtain ⟨m, hm⟩ :=
            decode3_commit codec msg (hcv.mp (by simp [hx])).2.2.2.1
        exact absurd hm (hn m)
    have hppsend : (∀ m, codec.dec msg ≠ some (.preprepare m)) →
        q.pp.nowSendableMessage c.unseal_ () = none := by
      intro hn
      cases hx : q.pp.nowSendableMessage c.unseal_ () with
      | none => rfl
      | some _ =>
        obtain ⟨msg', sigs', m, he', hm, -⟩ :=
          pp_send_spec pcall0 crypto codec st tr q d c hq1 (by simp [hx])
        rw [he] at he'
        simp only [Runtime.Event.message.injEq] at he'
        obtain ⟨rfl, -⟩ := he'
        exact absurd hm (hn m)
    have hctx2 :
        ∀ l', (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
        (EphemeralBroadcastImplementation.prepareContext q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src))) l' →
        True := fun _ _ => trivial
    clear hctx2
    rcases hdec : codec.dec msg with _ | (m | m | m)
    ·
      have hn1 : ∀ m, codec.dec msg ≠ some (.preprepare m) := by simp [hdec]
      have hn2 : ∀ m, codec.dec msg ≠ some (.prepare m) := by simp [hdec]
      have hn3 : ∀ m, codec.dec msg ≠ some (.commit m) := by simp [hdec]
      have hP : EphemeralBroadcastImplementation.prepareInterruptHelper q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = .noop := by
        unfold EphemeralBroadcastImplementation.prepareInterruptHelper
        simp [hcview hn3, hppsend hn1]
      have hC : EphemeralBroadcastImplementation.commitInterruptHelper q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = .noop := by
        unfold EphemeralBroadcastImplementation.commitInterruptHelper
        simp [hpview hn2, hppsend hn1, hpsend]
      have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr2, he]; simp [AbstractProtocol3.lockstep2, hdec]; rfl
      have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr3, he]; simp [AbstractProtocol3.lockstep3, hdec]; rfl
      rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr2 d _ h2
          (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0p,
        vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr3 d _ h3
          (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0c]
      have hP' : (EphemeralBroadcastImplementation.prepareContext q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
            .noop := hP
      have hC' : (EphemeralBroadcastImplementation.commitContext q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
            .noop := hC
      rw [hP', hC']
    ·
      have hn2 : ∀ m', codec.dec msg ≠ some (.prepare m') := by simp [hdec]
      have hn3 : ∀ m', codec.dec msg ≠ some (.commit m') := by simp [hdec]
      have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr2, he, (lockstep_preprepare codec d _ cr src msg ps m hdec).2.1];
            rfl
      have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr3, he, (lockstep_preprepare codec d _ cr src msg ps m hdec).2.2];
            rfl
      by_cases hgo : ¬ c.checkTimedOut () ∧
          (q.pp.nowSendableMessage c.unseal_ ()).isSome
      · obtain ⟨hto, hs⟩ := hgo
        obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨msg', sigs', m', he', -, hu, hget⟩ :=
          pp_send_spec pcall0 crypto codec st tr q d c hq1 hs
        rw [he] at he'
        simp only [Runtime.Event.message.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        rw [hsx, Option.get!_some] at hget
        have hP : (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
            .send s.1 s.2.2 := by
          show EphemeralBroadcastImplementation.prepareInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold EphemeralBroadcastImplementation.prepareInterruptHelper
          simp [hcview hn3, hto, hsx]
        have hC : (EphemeralBroadcastImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
            .wake s.2.2 s.1 s.2.1 := by
          show EphemeralBroadcastImplementation.commitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold EphemeralBroadcastImplementation.commitInterruptHelper
          simp [hpview hn2, hto, hsx]
        have hu' : (c.unseal_ s.2.2 ()).isSome := by rw [hget]; exact hu
        rw [vote_nextNodeLocal_vproof_send _ _ _ _ _ _ _ _ _ hnr2 d _ s.1
          s.2.2 h2 hP hps0 h0p hu',
          vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr3 d _ h3
            (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0c, hC]
        dsimp only
        rw [hget]
        rfl
      · have hP : (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
              .noop := by
          show EphemeralBroadcastImplementation.prepareInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold EphemeralBroadcastImplementation.prepareInterruptHelper
          rcases not_and_or.mp hgo with h | h
          · simp at h; simp [hcview hn3, h]
          · simp at h; simp [hcview hn3, h]
        have hC : (EphemeralBroadcastImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
              .noop := by
          show EphemeralBroadcastImplementation.commitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold EphemeralBroadcastImplementation.commitInterruptHelper
          rcases not_and_or.mp hgo with h | h
          · simp at h; simp [hpview hn2, h]
          · simp at h; simp [hpview hn2, h, hpsend]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr2 d _ h2
            (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0p,
          vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr3 d _ h3
            (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0c, hP, hC]
    ·
      have hn1 : ∀ m', codec.dec msg ≠ some (.preprepare m') := by simp [hdec]
      have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              (.message cr src msg ps) := by
        rw [htr2, he, (lockstep_prepare codec d _ cr src msg ps m hdec).2.1];
            rfl
      have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr3, he, (lockstep_prepare codec d _ cr src msg ps m hdec).2.2];
            rfl
      by_cases hacc : AbstractEphemeralVote.AcceptVoteHelper
          (AbstractProtocol3.codec2 codec)
          (EphemeralBroadcastAPI.checkViewProof c.unseal_)
            (pcall0.p (AbstractProtocol3.codec2 codec))
          st.extra.p.priv st.nodes.length st.nodes[d]!.get!.p d msg
            (EnumeratedNetwork.signMessages crypto ps src)
      · have hsome : (q.p.nowEnterView c.unseal_).isSome :=
            hpv.mpr ⟨hd.1, hd.2, by rw [h0p]; rfl, hacc⟩
        obtain ⟨e1, e2, e3, e4⟩ := hpvs hsome
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        rw [hw, Option.get!_some] at e1 e3 e4
        have hC : (EphemeralBroadcastImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
            .wake w.1 w.2.1 w.2.2 := by
          show EphemeralBroadcastImplementation.commitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold EphemeralBroadcastImplementation.commitInterruptHelper
          simp [hw]
        rw [vote_nextNodeLocal_vproof_msg_accept (applyCodec pcall0 codec).p
            crypto (AbstractProtocol3.codec2 codec)
            (computePrepareSend st.nodes) st.extra.p st.nodes.length
            st.time (transition2 crypto codec tr ctx0 (some q))
              st.nodes[d]!.get!.p hnr2 d _ cr src msg ps h2 hacc h0p e2,
          vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr3 d _ h3
            (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0c, hC]
        dsimp only
        rw [e1, e3, e4]
        rfl
      · have hnone : q.p.nowEnterView c.unseal_ = none := by
          cases hx : q.p.nowEnterView c.unseal_ with
          | none => rfl
          | some _ => exact absurd (hpv.mp (by simp [hx])).2.2.2 hacc
        have hC : (EphemeralBroadcastImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
              .noop := by
          show EphemeralBroadcastImplementation.commitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold EphemeralBroadcastImplementation.commitInterruptHelper
          simp [hnone, hppsend hn1, hpsend]
        rw [vote_nextNodeLocal_vproof_msg_reject (applyCodec pcall0 codec).p
            crypto (AbstractProtocol3.codec2 codec)
            (computePrepareSend st.nodes) st.extra.p st.nodes.length
            st.time (transition2 crypto codec tr ctx0 (some q))
              st.nodes[d]!.get!.p hnr2 d _ cr src msg ps h2 hacc,
          vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr3 d _ h3
            (fun v pf h => absurd (hC.symm.trans h) (by simp)) h0c, hC, h0p]
    ·
      have hn1 : ∀ m', codec.dec msg ≠ some (.preprepare m') := by simp [hdec]
      have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr2, he, (lockstep_commit codec d _ cr src msg ps m hdec).2.1]; rfl
      have h3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.commitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              (.message cr src msg ps) := by
        rw [htr3, he, (lockstep_commit codec d _ cr src msg ps m hdec).2.2]; rfl
      by_cases hacc : AbstractEphemeralVote.AcceptVoteHelper
          (AbstractProtocol3.codec3 codec)
          (EphemeralBroadcastAPI.checkViewProof c.unseal_)
            (pcall0.c (AbstractProtocol3.codec3 codec))
          st.extra.c.priv st.nodes.length st.nodes[d]!.get!.c d msg
            (EnumeratedNetwork.signMessages crypto ps src)
      · have hsome : (q.c.nowEnterView c.unseal_).isSome :=
            hcv.mpr ⟨hd.1, hd.2, by rw [h0c]; rfl, hacc⟩
        obtain ⟨e1, e2, e3, e4⟩ := hcvs hsome
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        rw [hw, Option.get!_some] at e1 e3 e4
        have hP : (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
            .wake w.1 w.2.1 w.2.2 := by
          show EphemeralBroadcastImplementation.prepareInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold EphemeralBroadcastImplementation.prepareInterruptHelper
          simp [hw]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr2 d _ h2
            (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0p, hP,
          vote_nextNodeLocal_vproof_msg_accept (applyCodec pcall0 codec).c
            crypto (AbstractProtocol3.codec3 codec)
            (computeCommitSend st.nodes) st.extra.c st.nodes.length
            st.time (transition3 crypto codec tr ctx0 (some q))
              st.nodes[d]!.get!.c hnr3 d _ cr src msg ps h3 hacc h0c e2]
        dsimp only
        rw [e1, e3, e4]
        rfl
      · have hnone : q.c.nowEnterView c.unseal_ = none := by
          cases hx : q.c.nowEnterView c.unseal_ with
          | none => rfl
          | some _ => exact absurd (hcv.mp (by simp [hx])).2.2.2 hacc
        have hP : (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
              .noop := by
          show EphemeralBroadcastImplementation.prepareInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold EphemeralBroadcastImplementation.prepareInterruptHelper
          simp [hnone, hppsend hn1]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr2 d _ h2
            (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0p, hP,
          vote_nextNodeLocal_vproof_msg_reject (applyCodec pcall0 codec).c
            crypto (AbstractProtocol3.codec3 codec)
            (computeCommitSend st.nodes) st.extra.c st.nodes.length
            st.time (transition3 crypto codec tr ctx0 (some q))
              st.nodes[d]!.get!.c hnr3 d _ cr src msg ps h3 hacc, h0c]

end Dest

theorem pp_send_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (hlr : match tr.base with
      | .local_ d _ _ => ¬ (RetiringStep st tr ∧ d = leader st)
      | .global _ => True) :
    (st.extra.pp.send.isSome →
      (next pcall crypto codec ctx0 st tr qy).extra.pp.send =
        st.extra.pp.send) ∧
    ((next pcall crypto codec ctx0 st tr qy).extra.pp.send.isSome →
      st.extra.pp.send.isSome ∨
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

theorem leaderok_state1 {P1 P2 P3 : Type} (st : State P1 P2 P3) :
    decide (∃ n, HonestNode (AbstractProtocol3.state1 st).nodes
        (AbstractPreprepare.leader (AbstractProtocol3.state1 st)) n ∧
          n.retired = false) = decide (LeaderOkC st) := by
  have hl : (AbstractProtocol3.state1 st).nodes.length = st.nodes.length :=
    (AbstractProtocol3.nodes1_spec st.nodes).symm
  have hL : AbstractPreprepare.leader (AbstractProtocol3.state1 st) =
      leader st := by unfold AbstractPreprepare.leader leader; rw [hl]; rfl
  rw [decide_eq_decide, exists_honestNode_iff_get!, hL, hl]
  unfold LeaderOkC LeaderOkNodes
  simp only [AbstractProtocol3.state1, getElem!_nodes1, Option.isSome_map]
  by_cases h1 : leader st < st.nodes.length <;> cases h2 :
    st.nodes[leader st]! <;> simp_all

theorem acceptMessage_codec1 {M1 M2 M3 Private : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (u : PreprepareAPI.UnsealQ)
    (priv : AbstractPreprepare.PrivateCall Private)
    (ex : AbstractPreprepare.ExtraState Private)
    (lok : Bool) (node : AbstractPreprepare.Node) (id : NodeID) (evt : Event)
    (h : AbstractPreprepare.AcceptMessage (AbstractProtocol3.codec1 codec) u
        priv ex lok node id evt) :
    AbstractPreprepare.AcceptMessage codec u priv ex lok node id evt := by
  unfold AbstractPreprepare.AcceptMessage at h ⊢
  cases evt with
  | message msg sigs =>
    obtain ⟨m, hm⟩ := decode1_preprepare codec msg h.1
    exact ⟨by simp [hm], h.2⟩
  | _ => exact h

theorem preprepare_nextNodeLocal_accept {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : AbstractPreprepare.PrivateCall Private)
    (ex : AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : AbstractPreprepare.Transition Private Nonce)
    (node : AbstractPreprepare.Node) (d : Nat) (ctx : PreprepareAPI.Context)
    (cr : Time) (src : NodeID) (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d ctx (.message cr src lmsg ps))
    (ha : AbstractPreprepare.AcceptMessage codec ctx.unseal_ priv ex
      leaderok node d (.message lmsg (EnumeratedNetwork.signMessages crypto ps src)))
    (hr : ¬ AbstractPreprepare.Retiring time tr) :
    (AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok leader time
      tr node).recv = some ((ctx.unseal_ (priv.decode lmsg).get! ()).get!.1,
          (priv.decode lmsg).get!) := by
  have hm : AbstractPreprepare.MessageTransitionOk crypto codec priv ex
      leaderok node tr := by
    unfold AbstractPreprepare.MessageTransitionOk; rw [hb]; exact ha
  unfold AbstractPreprepare.nextNodeLocal
  unfold AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte]
  rw [ite_eq_left hm]
  split
  next d' ctx' l' msg sigs hb' he =>
    rw [hb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
    obtain ⟨rfl, rfl, rfl⟩ := hb'
    rw [hb] at he
    simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rfl
  next hn =>
    exact (hn d ctx _ lmsg (EnumeratedNetwork.signMessages crypto ps src) hb
        (by rw [hb]; rfl)).elim

theorem prepareInterruptHelper_send_full (q : Query)
    (c : EphemeralBroadcastAPI.Context) (evt : Event) (v : ViewValue)
    (pf : ViewProof)
    (h : EphemeralBroadcastImplementation.prepareInterruptHelper q c
        evt = .send v pf) : (q.pp.nowSendableMessage c.unseal_ ()).isSome ∧
    v = (q.pp.nowSendableMessage c.unseal_ ()).get!.1 ∧
    pf = (q.pp.nowSendableMessage c.unseal_ ()).get!.2.2 := by
  unfold EphemeralBroadcastImplementation.prepareInterruptHelper at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4
  · exact absurd h (interruptWake_not_send _ _ _ _)
  · simp only [EphemeralVoteAPI.InterruptR.send.injEq] at h
    exact ⟨h4, h.1.symm, h.2.symm⟩

theorem vote_nextNodeLocal_send_fresh_vproof {Private Message Nonce : Type} {hash : Runtime.Hasher}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr)
    (hs : AbstractEphemeralVote.ContextStepOk hash node tr) (h0 : node.send = none)
    (h : (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
        tr node).send.isSome) :
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time tr
        node).vproof.isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨d, ctx, pf, hb, hi⟩ :=
    vote_nextNodeLocal_send_fresh vv crypto codec send ex size time
    tr node hnr v h0 hv
  by_cases hp : node.vproof.isSome
  · rw [vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hnr hp]; exact hp
  · have hu : (ctx.unseal_ pf ()).isSome := by
      have hs1 := hs.1
      rw [hb] at hs1
      have hnr' : ¬ ctx.retire () = true := fun h => hnr (by
        unfold AbstractEphemeralVote.Retiring; rw [hb]; exact ⟨h, trivial⟩)
      have := hs1 ⟨trivial, hnr'⟩
      unfold AbstractEphemeralVote.ValidSendContext at this
      rw [hi] at this
      exact this.1
    rw [vote_nextNodeLocal_vproof_send _ _ _ _ _ _ _ _ _ hnr d ctx v pf hb hi
        h0 (by simpa using hp) hu]
    rfl

theorem leaderOkC_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q) :
    let st' := next pcall crypto codec ctx0 st tr qy
    LeaderOkC st' → LeaderOkC st ∧
      (st.extra.pp.send.isSome → st'.extra.pp.send = st.extra.pp.send) := by
  intro st' ⟨hl1, hl2, hl3⟩
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  have hL : leader st' = leader st :=
      (leader_next pcall crypto codec ctx0 st tr qy).2.2.2.2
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
        fun _ => by show st'.extra.pp.send =
                     _; rw [show st'.extra = st.extra from h2]⟩
  · by_cases hdl : d = leader st ∧ d < st.nodes.length ∧ st.nodes[d]!.isSome
    · obtain ⟨rfl, hd⟩ := hdl
      obtain ⟨q, rfl⟩ := hq _ c l hb hd
      obtain ⟨hr, hnr, -, -⟩ :=
        nextNodes_dest_retired pcall crypto codec ctx0 st tr q _ c l hb hd
      have hl3' : ¬ ((nextNodes crypto codec ctx0 pcall st tr (some q))[leader
          st]!.get!.pp.retired = true) := by rw [← hN]; exact hl3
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
      have hl3' : ¬ st.nodes[leader st]!.get!.pp.retired = true := by
        rw [← hsame, ← hN]; exact hl3
      exact ⟨⟨hl1', hl2', hl3'⟩,
          (pp_send_next pcall crypto codec ctx0 st tr qy hlr).1⟩

theorem retired_timeout {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (d : Nat)
    (c : EphemeralBroadcastAPI.Context)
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
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr) (d : Nat)
    (ctx : EphemeralVoteAPI.Context) (t : Time)
    (hb : tr.base = .local_ d ctx (.timeout t)) :
    AbstractEphemeralVote.nextNodeActive vv crypto codec send ex size time
      tr node = node := by
  have hw : ¬ AbstractEphemeralVote.InterruptWakeOk node tr := by
    unfold AbstractEphemeralVote.InterruptWakeOk; rw [hb]; simp
  have hs : ¬ AbstractEphemeralVote.InterruptSendOk node tr := by
    unfold AbstractEphemeralVote.InterruptSendOk; rw [hb]; simp
  have hm : ¬ AbstractEphemeralVote.MessageVoteDormantOk vv crypto codec ex
      size node tr := by
    unfold AbstractEphemeralVote.MessageVoteDormantOk; rw [hb]; simp
        [EnumeratedNetwork.transitionEvent]
  unfold AbstractEphemeralVote.nextNodeActive
  simp only [hnr, hw, hs, hm, ↓reduceIte]

theorem preprepare_nextNodeLocal_timeout {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : AbstractPreprepare.PrivateCall Private)
    (ex : AbstractPreprepare.ExtraState Private)
    (leaderok : Bool) (leader : NodeID) (time : Time)
    (tr : AbstractPreprepare.Transition Private Nonce)
    (node : AbstractPreprepare.Node)
    (hr : ¬ AbstractPreprepare.Retiring time tr)
    (d : Nat) (ctx : PreprepareAPI.Context) (t : Time)
    (hb : tr.base = .local_ d ctx (.timeout t)) :
    AbstractPreprepare.nextNodeLocal crypto codec priv ex leaderok leader time
      tr node = node := by
  unfold AbstractPreprepare.nextNodeLocal
  unfold AbstractPreprepare.nextNodeRule
  simp only [hr, ↓reduceIte]
  refine ite_eq_right fun hm => ?_
  unfold AbstractPreprepare.MessageTransitionOk at hm
  rw [hb] at hm
  simp [EnumeratedNetwork.transitionEvent, AbstractPreprepare.AcceptMessage] at hm

theorem nextNodes_dest_timeout {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (t : Time)
    (hb : tr.base = .local_ d c (.timeout t))
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hnr : ¬ RetiringStep st tr) :
    let n := st.nodes[d]!.get!
    let n' := (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get!
    n'.pp = n.pp ∧ n'.p = n.p ∧ n'.c.vproof = n.c.vproof ∧
      n'.c.send = n.c.send ∧ n'.c.retired = n.c.retired := by
  intro n n'
  have e := nextNodes_dest pcall crypto codec ctx0 st tr q d c
      (.timeout t) hb hd
  simp only at e
  have hn' : n' = (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! :=
      rfl
  rw [e, Option.get!_some] at hn'
  have b1 : (transition1 crypto codec tr ctx0 (some q)).base = .local_ d
      (EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).pp
      (.timeout t) := by
        rw [transition1_local crypto codec tr ctx0 q d c _ hb]; rfl
  have b2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
      (EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).p
      (.timeout t) := by
        rw [transition2_local crypto codec tr ctx0 q d c _ hb]; rfl
  have b3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
      (EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).c
      (.timeout t) := by
        rw [transition3_local crypto codec tr ctx0 q d c _ hb]; rfl
  have h1 : ¬ AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) :=
    fun h => hnr ((transition1_retiring crypto codec tr ctx0 q d c _ st hb).1 h)
  have h2 : ¬ AbstractEphemeralVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) :=
    fun h => hnr ((transition2_retiring crypto codec tr ctx0 q d c _ st hb).1 h)
  have h3 : ¬ AbstractEphemeralVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) :=
    fun h => hnr ((transition3_retiring crypto codec tr ctx0 q d c _ st hb).1 h)
  rw [hn', preprepare_nextNodeLocal_timeout _ _ _ _ _ _ _ _ _ h1 d _ t b1,
    vote_nextNodeActive_timeout _ _ _ _ _ _ _ _ _ h2 d _ t b2,
    vote_nextNodeActive_timeout _ _ _ _ _ _ _ _ _ h3 d _ t b3]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem vote_nextExtra_basic {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractEphemeralVote.ExtraState Private)
    (perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring : Bool)
    (tr : AbstractEphemeralVote.ExtraTransition Private) :
    let ex' := AbstractEphemeralVote.nextExtra certx stable time delay ex
      perturb send send' delivered' retiring tr
    (retiring = true → ex'.deadline.isSome → ex'.deadline = ex.deadline) ∧
    ex'.params = ex.params := by
  intro ex'
  have hex : ex' = AbstractEphemeralVote.nextExtra certx stable time delay ex
      perturb send send' delivered' retiring tr := rfl
  clear_value ex'
  subst hex
  unfold AbstractEphemeralVote.nextExtra
  refine ⟨fun h1 h2 => ?_, rfl⟩
  dsimp only at h2 ⊢
  simp only [h1, ↓reduceIte] at h2 ⊢
  split_ifs at h2 ⊢ with c1
  · exact c1
  · simp at h2

theorem nextExtra_local_vote {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    let ex' := nextExtra crypto codec ctx0 pcall st tr (some q) nodes'
    RetiringStep st tr → ex'.p.deadline.isSome → ex'.p.deadline =
        st.extra.p.deadline := by
  intro ex'
  have hex : ex' = _ :=
      nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd
  clear_value ex'
  subst hex
  dsimp only
  refine fun hr => (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _).1 ?_
  exact decide_eq_true
      ((transition2_retiring crypto codec tr ctx0 q d c l st h).2 hr)

theorem nextExtra_local_vote_c {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    let ex' := nextExtra crypto codec ctx0 pcall st tr (some q) nodes'
    RetiringStep st tr → ex'.c.deadline.isSome → ex'.c.deadline =
        st.extra.c.deadline := by
  intro ex'
  have hex : ex' = _ :=
      nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd
  clear_value ex'
  subst hex
  dsimp only
  refine fun hr => (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _).1 ?_
  exact decide_eq_true
      ((transition3_retiring crypto codec tr ctx0 q d c l st h).2 hr)

theorem reachable_invar_nextNode_retiring {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h2 : Invar crypto codec st)
    (h3 : NodeInvar st id)
    (h5 : match tr.base with
      | .local_ dest ctx l =>
        dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True)
      | .global _ => False)
    (h7 :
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
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy
    NodeInvar st' id := by
  intro spec1 spec2 spec3 ctx0 pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h5; exact h5.elim
  rw [hb] at h5
  obtain ⟨rfl, hret, htime⟩ := h5
  have hrs :
      RetiringStep st tr := by unfold RetiringStep; rw [hb]; exact ⟨hret, htime⟩
  obtain ⟨q, rfl⟩ :=
      queryValidity_some crypto codec _ st tr.base qy h7 d c l hb h1
  have hq := queryValidity_some crypto codec _ st tr.base (some q) h7
  obtain ⟨hpp1, hpp2, hp', hc'⟩ :=
    (nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hb h1).1 hrs
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  replace hE : st'.extra = nextExtra crypto codec ctx0 pcall st tr (some q)
    (nextNodes crypto codec ctx0 pcall st tr (some q)) := hE
  have hL : EphemeralBroadcastRestriction.leader st' =
      EphemeralBroadcastRestriction.leader st :=
      (leader_next pcall crypto codec ctx0 st tr (some q)).2.2.2.2
  have hlen := nextNodes_length pcall crypto codec ctx0 st tr (some q)
  have hsome := nextNodes_isSome pcall crypto codec ctx0 st tr (some q)
  have hni := h3 h1
  set n := st.nodes[d]!.get! with hndef
  set n' :=
      (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! with hn'def
  have hstn : st'.nodes[d]!.get! = n' := by rw [hN]
  have ep : n'.p.send = n.p.send := by rw [hp']
  have ec : n'.c.send = n.c.send := by rw [hc']
  have epr : n'.p.retired = (n.p.retired || n.p.send.isSome) := by rw [hp']
  have ecr : n'.c.retired = (n.c.retired || n.c.send.isSome) := by rw [hc']
  have epv : n'.p.vproof = none := by rw [hp']
  have ecv : n'.c.vproof = none := by rw [hc']
  have epc : n'.p.recv = none := by rw [hp']
  have hcps : (computePrepareSend st.nodes).isSome →
      computePrepareSend st'.nodes = computePrepareSend st.nodes :=
    computePrepareSend_next pcall crypto codec ctx0 st tr (some q)
      (fun i hi hn hs' =>
        (nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hq i
            ⟨hi, hn⟩).1 hs')
  have hlok : LeaderOkC st' → LeaderOkC st ∧
      st'.extra.pp.send = st.extra.pp.send := by
    intro ⟨hl1, hl2, hl3⟩
    rw [hL] at hl1 hl2 hl3
    have hl1' : EphemeralBroadcastRestriction.leader st < st.nodes.length := by rw [hN,
                                                                                    hlen] at hl1; exact hl1
    have hl2' : st.nodes[EphemeralBroadcastRestriction.leader st]!.isSome := by rw [hN,
                                                                                    hsome] at hl2; exact hl2
    obtain ⟨hx1, hx2⟩ := nextExtra_local_pp_send pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb h1
    have hpe : st'.extra.pp = (nextExtra crypto codec ctx0 pcall st tr (some q)
      (nextNodes crypto codec ctx0 pcall st tr (some q))).pp := by rw [hE]
    by_cases hdl : d = EphemeralBroadcastRestriction.leader st
    · subst hdl
      rw [hN] at hl3
      change ¬ n'.pp.retired = true at hl3
      rw [hpp2] at hl3
      simp only [decide_true, Bool.true_and, Bool.or_eq_true, not_or] at hl3
      obtain ⟨hl3a, hl3b⟩ := hl3
      have hnone : st.extra.pp.send = none := by
        cases h : st.extra.pp.send <;> simp_all
      refine ⟨⟨hl1', hl2', hl3a⟩, ?_⟩
      rw [hpe, (hx1
        ⟨(transition1_retiring crypto codec tr ctx0 q _ c l st hb).2 hrs,
        rfl⟩).1, hnone]
    · have hsame : st'.nodes[EphemeralBroadcastRestriction.leader st]! =
          st.nodes[EphemeralBroadcastRestriction.leader st]! := by
        rw [hN]
        exact nextNodes_getElem!_ne pcall crypto codec ctx0 st tr (some q) _
            (by rw [hb]; exact hdl)
      rw [hsame] at hl3
      exact ⟨⟨hl1', hl2', hl3⟩, by rw [hpe]; exact hx2 (Or.inl hdl)⟩
  have hret' : RetiredAt n' ↔ (n.pp.retired ||
      (decide (d = EphemeralBroadcastRestriction.leader st) &&
      st.extra.pp.send.isSome))
      = true ∨ (n.p.retired || n.p.send.isSome) = true ∨
        (n.c.retired || n.c.send.isSome) = true := by
    unfold RetiredAt; rw [hpp2, epr, ecr]
  intro hid'
  rw [hstn]
  have hnp : n'.p.send.isSome → RetiredAt n' :=
      fun h => hret'.2 (Or.inr (Or.inl (by rw [← ep, h, Bool.or_true])))
  have hnc : n'.c.send.isSome → RetiredAt n' :=
      fun h => hret'.2 (Or.inr (Or.inr (by rw [← ec, h, Bool.or_true])))
  refine ⟨by rw [epv, ecv], fun hn h => absurd (hnp h) hn,
              fun hn h => absurd (hnc h) hn,
    fun _ => ⟨hpp1 ▸ rfl, by rw [epv]; rfl, by rw [epc]; rfl⟩,
    fun h => by rw [hpp1] at h; exact absurd h (by simp),
    fun h => by rw [hpp1] at h; exact absurd h (by simp),
    fun h => by rw [epc] at h; exact absurd h (by simp),
    fun hn h => absurd (hnp h) hn, fun hn h => absurd (hnc h) hn, fun h =>
                             ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  ·
    rw [ec] at h ⊢
    obtain ⟨h1', h2'⟩ := hni.cSendQuorum h
    rw [hcps h1']
    exact ⟨h1', h2'⟩
  ·
    obtain ⟨hps, hlc⟩ := h
    obtain ⟨hlc', hpe⟩ := hlok hlc
    rw [hpe]
    exact hni.pSendProposed ⟨by rw [← ep]; exact hps, hlc'⟩
  · rw [hpp2] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [hL]
    rcases h with h | ⟨h, -⟩
    · exact hni.ppRetired h
    · exact h
  · rw [epr] at h
    simp only [Bool.or_eq_true] at h
    rw [ep]
    rcases h with h | h
    · exact hni.pRetired h
    · exact h
  · rw [ecr] at h
    simp only [Bool.or_eq_true] at h
    rw [ec]
    rcases h with h | h
    · exact hni.cRetired h
    · exact h

theorem reachable_invar_nextNode {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (hinv : Invar crypto codec st)
    (h2 : NodeInvar st id)
    (hlatch : LatchStep st tr)
    (h4 :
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
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy
    NodeInvar st' id := by
  intro spec1 spec2 spec3 ctx0 pcall st'
  by_cases hret : match tr.base with
      | .local_ dest ctx l =>
        dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True)
      | .global _ => False
  · exact reachable_invar_nextNode_retiring pcall0 crypto cparams codec st tr qy
      id h1 hinv h2 hret h4
  have hq := queryValidity_some crypto codec _ st tr.base qy h4
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  obtain ⟨-, -, -, hlen, hL⟩ := leader_next pcall crypto codec ctx0 st tr qy
  replace hlen : st'.nodes.length = st.nodes.length := hlen
  replace hL : leader st' = leader st := hL
  have hlok : LeaderOkC st' → LeaderOkC st ∧
      (st.extra.pp.send.isSome → st'.extra.pp.send = st.extra.pp.send) :=
    leaderOkC_next pcall crypto codec ctx0 st tr qy hq
  have hcps : (computePrepareSend st.nodes).isSome →
      computePrepareSend st'.nodes = computePrepareSend st.nodes :=
    computePrepareSend_next pcall crypto codec ctx0 st tr qy (fun i hi hn hs' =>
        (nextNodes_node_facts pcall crypto codec ctx0 st tr qy hq i
            ⟨hi, hn⟩).1 hs')
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14⟩ := h2 h1
  rw [← hL] at o12
  intro _
  rcases nextNodes_getElem! pcall crypto codec ctx0 st tr qy
      id with he | ⟨c, l, hb, hd, -, he⟩
  ·
    rw [← hN] at he
    rw [he]
    refine ⟨o1, o2, o3, o4, fun ⟨hr, hl⟩ => ?_, fun hr => ?_, fun hr => ?_, o8,
      o9, fun hc => ?_, fun ⟨hp, hl⟩ => ?_, o12, o13, o14⟩
    · obtain ⟨hlc, hsnd⟩ := hlok hl
      have := o5 ⟨hr, hlc⟩
      rw [hsnd this]; exact this
    · have := o6 hr
      by_cases hs' : st'.extra.pp.send.isSome
      · simp only [hs', ↓reduceIte]
      · simp only [hs', Bool.false_eq_true, ↓reduceIte]
        intro hl
        obtain ⟨hlc, hsnd⟩ := hlok hl
        have hs0 : ¬ st.extra.pp.send.isSome :=
            fun h => hs' (by rw [hsnd h]; exact h)
        simp only [hs0, Bool.false_eq_true, ↓reduceIte] at this
        exact this hlc
    · obtain ⟨a, b⟩ := o7 hr
      rw [hcps a]; exact ⟨a, b⟩
    · obtain ⟨a, b⟩ := o10 hc
      rw [hcps a]; exact ⟨a, b⟩
    · obtain ⟨hlc, hsnd⟩ := hlok hl
      have := o11 ⟨hp, hlc⟩
      rw [hsnd this]; exact this
  ·
    obtain ⟨q, hq', hq1, hq2, hq3⟩ :=
        queryOk_dest pcall0 crypto cparams codec st tr qy id c l h4 hb h1
    subst hq'
    have hrs : ¬ RetiringStep st tr := fun h => hret (by
      rw [hb]; unfold RetiringStep at h; rw [hb] at h; exact ⟨rfl, h⟩)
    have hnr1 : ¬ AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) := fun h =>
        hrs ((transition1_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)) := fun h =>
        hrs ((transition2_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hnr3 : ¬ AbstractEphemeralVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)) := fun h =>
        hrs ((transition3_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hcs2 :=
        (vote_contextStepOk_local pcall0 crypto cparams codec st tr q id c l
        hlatch h4 hb).1
    rw [pNodeAt_local st tr id c l hb h1] at hcs2
    have hrr := (nextNodes_dest_retired pcall crypto codec ctx0 st tr q id c
        l hb h1).2.1 hrs
    have hTO : RetiredAt st.nodes[id]!.get! →
        (nextNodes crypto codec ctx0 pcall st tr (some q))[id]!.get!.pp =
          st.nodes[id]!.get!.pp ∧
        (nextNodes crypto codec ctx0 pcall st tr (some q))[id]!.get!.p =
          st.nodes[id]!.get!.p ∧
        (nextNodes crypto codec ctx0 pcall st tr (some q))[id]!.get!.c.vproof =
          st.nodes[id]!.get!.c.vproof ∧
        (nextNodes crypto codec ctx0 pcall st tr (some q))[id]!.get!.c.send =
          st.nodes[id]!.get!.c.send := by
      intro hr
      obtain ⟨t, ht⟩ := retired_timeout st tr id c l hlatch hb h1 hr hrs
      subst ht
      obtain ⟨e1, e2, e3, e4, -⟩ :=
        nextNodes_dest_timeout pcall crypto codec ctx0 st tr q id c t hb h1 hrs
      exact ⟨e1, e2, e3, e4⟩
    have he' := he
    rw [he', Option.get!_some] at hrr hTO
    dsimp only at hrr hTO
    rw [← hN] at he
    rw [he]
    simp only [Option.get!_some]
    set node := st.nodes[id]!.get! with hnode
    set pp' :=
      AbstractPreprepare.nextNodeLocal crypto codec pcall.pp st.extra.pp
      (decide (LeaderOkC st)) (leader st) st.time
      (transition1 crypto codec tr ctx0 (some q)) node.pp with hpp'
    set p' := AbstractEphemeralVote.nextNodeLocal pcall.p crypto
      (AbstractProtocol3.codec2 codec)
      (computePrepareSend st.nodes) st.extra.p st.nodes.length st.time
      (transition2 crypto codec tr ctx0 (some q)) node.p with hp'
    set c' := AbstractEphemeralVote.nextNodeLocal pcall.c crypto
      (AbstractProtocol3.codec3 codec)
      (computeCommitSend st.nodes) st.extra.c st.nodes.length st.time
      (transition3 crypto codec tr ctx0 (some q)) node.c with hc'
    obtain ⟨rpp, rp, rc⟩ := hrr
    have hretiff : RetiredAt (⟨pp', p', c'⟩ : Node) ↔ RetiredAt node := by
      unfold RetiredAt; dsimp only; rw [rpp, rp, rc]
    have hpfresh : node.p.send = none → p'.send.isSome → ¬ RetiredAt node := by
      intro h0 hs hr; rw [(hTO hr).2.1, h0] at hs; exact absurd hs (by simp)
    have hcfresh0 : node.c.send = none → c'.send.isSome → ¬ RetiredAt node := by
      intro h0 hs hr; rw [(hTO hr).2.2.2, h0] at hs; exact absurd hs (by simp)
    have hcfresh : node.c.send = none → c'.send.isSome →
        ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs ∧
          AbstractEphemeralVote.AcceptCertificateHelper
            (AbstractProtocol3.codec2 codec)
            (EphemeralBroadcastAPI.checkViewProof c.unseal_)
            (pcall0.p (AbstractProtocol3.codec2 codec)) st.extra.p.priv
              (computePrepareSend st.nodes)
            st.nodes.length node.p id msg sigs ∧
          c'.send = some (computePrepareSend st.nodes).get! := by
      intro h0 hs
      have hnr0 := hcfresh0 h0 hs
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨msg, sigs, he', hacc, hvv, -⟩ :=
        commit_sendFresh_dest pcall0 crypto codec ctx0 st tr q
        id c l hb hnr3 (fun h => hnr0 (Or.inr (Or.inl h))) hq2 v h0 hv
      exact ⟨msg, sigs, he', hacc, by rw [hv, hvv]⟩
    have c5 : pp'.recv.isSome ∧ LeaderOkC st' → st'.extra.pp.send.isSome := by
      rintro ⟨hr, hl⟩
      obtain ⟨hlc, hsnd⟩ := hlok hl
      rcases preprepare_nextNodeLocal_cases crypto codec pcall.pp
          st.extra.pp _ _ _
          (transition1 crypto codec tr ctx0 (some q)) node.pp hnr1 with
        hk | ⟨_, _, _, _, _, _, _, _, hacc, _⟩
      · rw [hpp', hk] at hr
        have := o5 ⟨hr, hlc⟩
        rw [hsnd this]; exact this
      · have := (hacc.2.2.2.2.2 (decide_eq_true hlc)).1
        rw [hsnd this]; exact this
    have c7 : p'.recv.isSome → (computePrepareSend st'.nodes).isSome ∧
        (computePrepareSend st'.nodes).get! = p'.recv.get!.2 := by
      intro hr
      rcases vote_nextNodeLocal_recv_cases pcall.p crypto
          (AbstractProtocol3.codec2 codec)
          (computePrepareSend st.nodes) st.extra.p st.nodes.length st.time
          (transition2 crypto codec tr ctx0 (some q)) node.p hnr2 hcs2 with
        hk | ⟨-, hps, cert, hk⟩
      · rw [hp', hk] at hr ⊢
        obtain ⟨a, b⟩ := o7 hr
        rw [hcps a]; exact ⟨a, b⟩
      · rw [hp', hk, hcps hps]; exact ⟨hps, rfl⟩
    have c8 : ¬ RetiredAt node → p'.send.isSome →
        pp'.recv.isSome ∧ p'.send.get! = pp'.recv.get!.1 := by
      intro hnr0 hs
      by_cases h0 : node.p.send.isSome
      · rw [hp', vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ h0]
        obtain ⟨a, b⟩ := o8 hnr0 h0
        rw [hpp', preprepare_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ a hnr1]
        exact ⟨a, b⟩
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨d', ctx2, pf, hb2, hi⟩ :=
          vote_nextNodeLocal_send_fresh _ _ _ _ _ _ _ _ _ hnr2 v
          (by simpa using h0) hv
        rw [transition2_local crypto codec tr ctx0 q id c l hb] at hb2
        obtain ⟨l2, hl2, -⟩ := lockstep2_local codec id
          (EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
        simp only [hl2, EnumeratedNetwork.Transition.local_.injEq] at hb2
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
          simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq]
              at he''
          obtain ⟨rfl, rfl⟩ := he''
          have htr1 := transition1_local crypto codec tr ctx0 q id c _ hb
          rw [(lockstep_preprepare codec id _ cr src lmsg ps m hm).1] at htr1
          have hacc' := acceptMessage_codec1 codec _ _ _ _ _ _ _ hacc
          rw [leaderok_state1] at hacc'
          have hrec :=
            preprepare_nextNodeLocal_accept crypto codec pcall.pp st.extra.pp _
            (leader st) st.time
            (transition1 crypto codec tr ctx0 (some q)) node.pp id _ cr src lmsg
              ps (by rw [htr1])
            (by simp only [AbstractProtocol3.state1, nodes1_get]
                 at hacc'; exact hacc') hnr1
          rw [hpp', hrec, hv, hvv, hget]
          exact ⟨rfl, rfl⟩
        | _ =>
          rw [hb] at he'
          simp [EnumeratedNetwork.transitionEvent] at he'
    have c9 : ¬ RetiredAt node → c'.send.isSome →
        p'.recv.isSome ∧ c'.send.get! = p'.recv.get!.2 := by
      intro hnr0 hs
      by_cases h0 : node.c.send.isSome
      · rw [hc', vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ h0]
        obtain ⟨a, b⟩ := o9 hnr0 h0
        rcases vote_nextNodeLocal_recv_cases pcall.p crypto
            (AbstractProtocol3.codec2 codec)
            (computePrepareSend st.nodes) st.extra.p st.nodes.length st.time
            (transition2 crypto codec tr ctx0 (some q)) node.p hnr2 hcs2 with
          hk | ⟨hk0, -, -⟩
        · rw [hp', hk]; exact ⟨a, b⟩
        · rw [hk0] at a; simp at a
      · obtain ⟨msg, sigs, he', hacc, hcv⟩ := hcfresh (by simpa using h0) hs
        obtain ⟨cert, hrec⟩ :=
          prepare_receive_dest pcall0 crypto codec ctx0 st tr q id c l hb hnr2
            hq2 msg sigs he' hacc
        rw [hp', hrec, hcv]
        exact ⟨rfl, rfl⟩
    refine ⟨?_, fun hnr hs => ?_, fun hnr hs => ?_, fun hr => ?_, c5,
      fun hr => ?_, c7, fun hnr => c8 (fun h => hnr (hretiff.2 h)), fun hnr =>
        c9 (fun h => hnr (hretiff.2 h)),
      fun hc => ?_, fun ⟨hp, hl⟩ => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    ·
      by_cases hr : RetiredAt node
      · obtain ⟨-, e2, e3, -⟩ := hTO hr
        show p'.vproof = c'.vproof
        rw [e2, e3]; exact o1
      by_cases hv : node.p.vproof.isSome
      · rw [hp', hc', vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _
          _ _ hnr2 hv,
          vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hnr3
            (by rw [← o1]; exact hv)]
        exact o1
      · have h0p : node.p.vproof = none := by simpa using hv
        have h0c : node.c.vproof = none := by rw [← o1]; exact h0p
        have hps0 : node.p.send = none := by
          cases hx : node.p.send with
          | none => rfl
          | some _ => have := o2 hr (by simp [hx]); exact absurd this hv
        exact v_proof_sync_dest pcall0 crypto codec ctx0 st tr q id c l hb h1
          hq1 hq2 hq3 h0p h0c
          hps0 hnr2 hnr3 (fun h => hr (Or.inr (Or.inl h)))
    ·
      have hnr0 : ¬ RetiredAt node := fun h => hnr (hretiff.2 h)
      by_cases h0 : node.p.send.isSome
      · have hv := o2 hnr0 h0
        rw [hp', vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hnr2 hv];
            exact hv
      · exact vote_nextNodeLocal_send_fresh_vproof _ _ _ _ _ _ _ _
          _ hnr2 hcs2 (by simpa using h0) hs
    ·
      have hnr0 : ¬ RetiredAt node := fun h => hnr (hretiff.2 h)
      by_cases h0 : node.c.send.isSome
      · have hv := o3 hnr0 h0
        rw [hc', vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hnr3 hv];
            exact hv
      · obtain ⟨msg, sigs, -, hacc, -⟩ := hcfresh (by simpa using h0) hs
        have hv : node.c.vproof.isSome := by rw [← o1]; exact hacc.2.2.1
        rw [hc', vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hnr3 hv];
            exact hv
    ·
      have hr0 := hretiff.1 hr
      obtain ⟨e1, e2, -, -⟩ := hTO hr0
      show pp'.recv.isNone ∧ p'.vproof.isNone ∧ p'.recv.isNone
      rw [e1, e2]; exact o4 hr0
    ·
      by_cases hs' : st'.extra.pp.send.isSome
      · simp only [hs', ↓reduceIte]
      · simp only [hs', Bool.false_eq_true, ↓reduceIte]
        intro hl
        obtain ⟨hlc, hsnd⟩ := hlok hl
        have hs0 : ¬ st.extra.pp.send.isSome :=
            fun h => hs' (by rw [hsnd h]; exact h)
        rcases preprepare_nextNodeLocal_cases crypto codec pcall.pp
            st.extra.pp _ _ _
            (transition1 crypto codec tr ctx0 (some q)) node.pp hnr1 with
          hk | ⟨_, _, _, _, _, _, _, _, hacc, _⟩
        · rw [hpp', hk] at hr
          have := o6 hr
          simp only [hs0, Bool.false_eq_true, ↓reduceIte] at this
          exact this hlc
        · exact hs0 (hacc.2.2.2.2.2 (decide_eq_true hlc)).1
    ·
      by_cases h0 : node.c.send.isSome
      · have hcs : c'.send = node.c.send :=
            vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ h0
        obtain ⟨a, b⟩ := o10 h0
        rw [hcps a, hcs]; exact ⟨a, b⟩
      · have hnr0 := hcfresh0 (by simpa using h0) hc
        obtain ⟨a9, b9⟩ := c9 hnr0 hc
        obtain ⟨a7, b7⟩ := c7 a9
        exact ⟨a7, by rw [b9, b7]⟩
    ·
      obtain ⟨hlc, hsnd⟩ := hlok hl
      by_cases h0 : node.p.send.isSome
      · have := o11 ⟨h0, hlc⟩
        rw [hsnd this]; exact this
      · have hnr0 := hpfresh (by simpa using h0) hp
        exact c5 ⟨(c8 hnr0 hp).1, hl⟩
    ·
      have h' : node.pp.retired = true := by rw [← rpp]; exact h
      exact o12 h'
    ·
      have h' : node.p.retired = true := by rw [← rp]; exact h
      have := o13 h'
      show p'.send.isSome
      rw [hp', vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ this]; exact this
    ·
      have h' : node.c.retired = true := by rw [← rc]; exact h
      have := o14 h'
      show c'.send.isSome
      rw [hc', vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ this]; exact this

theorem computeSendBy_set (f : Node → Option ViewValue)
    (nodes nodes' : List (Option Node)) (id : Nat)
    (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i ≠ id → nodes'[i]! = nodes[i]!)
    (h4 : computeSendBy f nodes = none)
    (h5 : id < nodes.length) (h6 : nodes[id]!.isSome)
    (h7 : f nodes[id]!.get! = none) (h8 : (computeSendBy f nodes').isSome) :
    computeSendBy f nodes' = f nodes'[id]!.get! := by
  have hhon : AbstractEphemeralBroadcast.seqHonest nodes' =
      AbstractEphemeralBroadcast.seqHonest nodes := by
    apply List.ext_getElem
    · simp [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes, h1]
    · intro i hi hi'
      have hil : i < nodes.length := by
        simpa [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes]
          using hi'
      have := h2 i hil
      rw [getElem!_pos nodes' i (by omega), getElem!_pos nodes i hil] at this
      simpa [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes]
          using this
  set honest :=
      Partition.count (AbstractEphemeralBroadcast.seqHonest nodes) with hhonest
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

theorem set_prepare_send {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : (computePrepareSend st.nodes).isNone)
    (h2 : id < st.nodes.length)
    (h3 : st.nodes[id]!.isSome)
    (h4 : st.nodes[id]!.get!.p.send.isNone)
    (h5 :
      let pcall := applyCodec pcall0 codec
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
      let st' := next pcall crypto codec ctx0 st tr qy
      st'.nodes[id]!.get!.p.send.isSome ∧
      (computePrepareSend st'.nodes).isSome) :
    let pcall := applyCodec pcall0 codec
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    computePrepareSend st'.nodes = st'.nodes[id]!.get!.p.send := by
  intro pcall spec1 spec2 spec3 ctx0 st'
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
    cases hs : st.nodes[id]!.get!.p.send <;> simp_all
  have hne : ∀ i, i ≠ id → (nextNodes crypto codec ctx0 pcall st tr qy)[i]! =
      st.nodes[i]! := by
    intro i hi
    apply nextNodes_getElem!_ne
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · trivial
    · rw [hb] at hdest; simp only at hdest; rw [hdest]; exact fun h => hi h.symm
  exact computeSendBy_set (·.p.send) st.nodes _ id
    (nextNodes_length pcall crypto codec ctx0 st tr qy)
    (fun i _ => nextNodes_isSome pcall crypto codec ctx0 st tr qy i) hne
    (Option.not_isSome_iff_eq_none.mp (by simpa using h1)) h2 h3
    (Option.not_isSome_iff_eq_none.mp (by simpa using h4)) h5b

theorem leaderOkC_iff_a {P1 P2 P3 : Type} (st : State P1 P2 P3) (hs : Sane st) :
    LeaderOkC st ↔ LeaderOkA st := by
  have hlr := hs.leaderRetired
  unfold LeaderOkC LeaderOkNodes LeaderOkA RetiredAt
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun hr => h3 (hlr ⟨h1, h2, hr⟩)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun hp => h3 (Or.inl (by simpa using hp))⟩

theorem commit_send_is_proposal {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)

    (hs : Sane st) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    (AbstractEphemeralBroadcast.computeCommitSend ast.nodes).isSome →
      ast.extra.send.isSome ∧
      (AbstractEphemeralBroadcast.computeCommitSend ast.nodes).get! =
        ast.extra.send.get!.1 := by
  intro ast hc
  have hni := hs.nodes
  have hcs : AbstractEphemeralBroadcast.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  rw [hcs] at hc ⊢
  obtain ⟨k, hk, hkn, hks⟩ := computeCommitSend_isSome_node st.nodes hc
  have hk1 := hni k ⟨hk, hkn⟩
  have hcsend : st.nodes[k]!.get!.c.send.isSome := by rw [hks]; exact hc
  obtain ⟨hps, hpv⟩ := hk1.cSendQuorum hcsend
  obtain ⟨k1, hk1l, hk1n, hk1s⟩ := computePrepareSend_isSome_node st.nodes hps
  have hk1i := hni k1 ⟨hk1l, hk1n⟩
  have hpsend : st.nodes[k1]!.get!.p.send.isSome := by rw [hk1s]; exact hps
  have hval : (computeCommitSend st.nodes).get! =
      st.nodes[k1]!.get!.p.send.get! := by rw [← hks, hpv, hk1s]
  have hsend : ast.extra.send = interpretSend st := rfl
  rw [hsend]
  unfold interpretSend
  dsimp only
  by_cases hpp : st.extra.pp.send.isSome
  · simp only [hpp, ↓reduceIte, Option.isSome_some, Option.get!_some, true_and]
    rw [hval]
    exact (hs.ctxNodes k1 ⟨hk1l, hk1n⟩).pSendProposal
        ⟨hs.ppSendLeader hpp, hpp, hpsend⟩
  ·
    have hl : ¬ LeaderOkA st := fun ha =>
      hpp (hk1i.pSendProposed ⟨hpsend, (leaderOkC_iff_a st hs).2 ha⟩)
    simp only [hpp, Bool.false_eq_true, ↓reduceIte, hl,
      not_false_eq_true, hps, and_self,
      Option.isSome_some, Option.get!_some, true_and]
    rw [hval, hk1s]

theorem concrete_validContext {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Query) (evt : Event)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 :
      let refn := @interpretNode M1 M2 M3 P1 P2 P3
      let refst := @interpretExtraState M1 M2 M3 P1 P2 P3
      let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
      match tr.base with
      | .local_ _ ctx _ =>
        AbstractEphemeralBroadcast.ValidContextExtra ast.extra ctx.unseal_ ∧
        AbstractEphemeralBroadcast.ValidContextNodes ast.nodes ctx.unseal_
      | .global _ => True) :
    (match tr.base with
      | .local_ _ ctx _ => AbstractPreprepare.ValidContextHelper
          st.extra.pp.send ctx.unseal_
      | .global _ => True) ∧
    (let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
     let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
       (Nonce := Nonce)
     let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
       (Nonce := Nonce)
     let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
     let tr2 := transition2 crypto codec tr ctx0 (some qy)
     let evt2 := EnumeratedNetwork.transitionEvent crypto tr2.base
     match tr.base with
     | .local_ _ ctx _ =>
       ValidPrepareContext st.nodes
           (EphemeralBroadcastImplementation.prepareContext qy ctx evt2)
     | .global _ => True) := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h1; exact h1.elim
  rw [hb] at h2
  obtain ⟨hx, hn⟩ := h2
  refine ⟨fun hs => ?_, ?_⟩
  · have := hx
    simp only [AbstractEphemeralBroadcast.ValidContextExtra,
               ProofBuilder.semiInterpretStateExtra,
      interpretExtraState, interpretSend, hs, ↓reduceIte, Option.get!_some,
        Option.isSome_some,
      and_true, forall_const] at this
    exact this
  · intro spec1 spec2 spec3 ctx0 tr2 evt2 id hid hv
    have := ((AbstractEphemeralBroadcast.validContextNodes_iff _ _).1 hn) id (by
      refine ⟨by simpa [ProofBuilder.semiInterpretStateExtra,
        ProofBuilder.semiInterpretNodes_spec] using hid.1, ?_⟩
      show (ProofBuilder.semiInterpretNodes interpretNode codec st)[id]!.isSome
      rw [getElem!_interpretNodes]; simpa using hid.2)
    unfold AbstractEphemeralBroadcast.ValidContextAt at this
    simp only [ProofBuilder.semiInterpretStateExtra] at this
    rw [getElem!_interpretNodes] at this
    obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.mp hid.2
    simp only [hn', Option.map_some, Option.get!_some, interpretNodeHelper]
        at this hv ⊢
    exact this hv

theorem valid_prepare_commitContext {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce)
    (qy : EphemeralBroadcastImplementation.Query3) (evt : Event)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (h3 :
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
      let tr2 := transition2 crypto codec tr ctx0 (some qy)
      let evt2 := EnumeratedNetwork.transitionEvent crypto tr2.base
      match tr.base with
      | .local_ _ ctx _ =>
        ValidPrepareContext st.nodes
            (EphemeralBroadcastImplementation.prepareContext qy ctx evt2)
      | .global _ => True) :
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let tr3 := transition3 crypto codec tr ctx0 (some qy)
    let evt3 := EnumeratedNetwork.transitionEvent crypto tr3.base
    match tr.base with
    | .local_ _ ctx _ =>
      ValidCommitContext st.nodes
          (EphemeralBroadcastImplementation.commitContext qy ctx evt3)
    | .global _ => True := by
  intro spec1 spec2 spec3 ctx0 tr3 evt3
  split
  next d c l hb =>
    simp only [hb] at h3
    intro id hid hv
    have hni := (h2.nodes id hid).vproofEq
    have := h3 id hid (by rw [hni]; exact hv)
    rw [hni] at this
    exact this
  · trivial
theorem reachable_invar_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (hbcs : BroadcastContextStep codec st tr) (h2 :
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
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy
    Invar crypto codec st' := by
  intro spec1 spec2 spec3 ctx0 pcall st'
  have hlatch : LatchStep st tr := hbcs.1
  obtain ⟨hN, hE, hD⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  replace hE : st'.extra = nextExtra crypto codec ctx0 pcall st tr qy
    (nextNodes crypto codec ctx0 pcall st tr qy) := hE
  replace hD : st'.delay = st.delay := hD
  obtain ⟨hppP, hpP, hcP, hlen, hL⟩ :=
      leader_next pcall crypto codec ctx0 st tr qy
  replace hlen : st'.nodes.length = st.nodes.length := hlen
  replace hL : EphemeralBroadcastRestriction.leader st' =
      EphemeralBroadcastRestriction.leader st := hL
  have hvalid : ∀ i, (i < st'.nodes.length ∧ st'.nodes[i]!.isSome) ↔
      (i < st.nodes.length ∧ st.nodes[i]!.isSome) := by
    intro i; rw [hlen, hN, nextNodes_isSome]
  have hq := queryValidity_some crypto codec _ st tr.base qy h2
  have hni' : NodesInvar st' := by
    intro id
    by_cases hid : id < st.nodes.length ∧ st.nodes[id]!.isSome
    · exact reachable_invar_nextNode pcall0 crypto cparams codec st tr qy id hid
        h1 (h1.nodes id) hlatch h2
    · intro hid'; exact absurd ((hvalid id).mp hid') hid
  have hppdel' := reachable_invar_next_preprepare_delivered pcall0 crypto
    cparams codec st tr qy h1 h2
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · obtain ⟨ht, hst⟩ := next_global_time pcall crypto codec ctx0 st tr qy g hb
    have hn0 : nextNodes crypto codec ctx0 pcall st tr qy = st.nodes := by
      unfold nextNodes; rw [hb]
    have he0 : nextExtra crypto codec ctx0 pcall st tr qy
        (nextNodes crypto codec ctx0 pcall st tr qy) = st.extra := by
      unfold nextExtra; rw [hb]
    exact sane_frame st st' h1 (hN.trans hn0) (hE.trans he0) hD ht hst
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
    exact sane_frame st st' h1 (hN.trans hn0)
      (hE.trans he0) hD (Or.inl ht) (Or.inl hst)
  obtain ⟨q, hq', _⟩ :=
      (queryValidity_local crypto codec _ st tr.base qy d c l hb h2).1 hd
  subst hq'
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hq
  obtain ⟨hdr, hdnr, -, -⟩ :=
    nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hb hd
  have e4 := nextExtra_local_vote pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  obtain ⟨x1, x2⟩ := nextExtra_local_pp_send pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at e4 x1 x2
  have hsm' := seqHonest_next pcall crypto codec ctx0 st tr (some q)
  replace hsm' : AbstractEphemeralBroadcast.seqHonest st'.nodes =
    AbstractEphemeralBroadcast.seqHonest st.nodes := hsm'
  replace hppP : st'.extra.pp.params = st.extra.pp.params := hppP
  replace hpP : st'.extra.p.params = st.extra.p.params := hpP
  replace hcP : st'.extra.c.params = st.extra.c.params := hcP
  replace ht : st'.time = st.time := ht
  replace hst : st'.stable = st.stable := hst
  have hcps : (computePrepareSend st.nodes).isSome →
      computePrepareSend st'.nodes = computePrepareSend st.nodes :=
    computePrepareSend_next pcall crypto codec ctx0 st tr (some q)
      (fun i hi hn hs' => (F i ⟨hi, hn⟩).1 hs')
  have hLRiff : AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) ↔ RetiringStep st tr :=
        transition1_retiring crypto codec tr ctx0 q d c l st hb
  have hppx :
      ¬ (RetiringStep st tr ∧ d = EphemeralBroadcastRestriction.leader st) →
      (st.extra.pp.send.isSome → st'.extra.pp.send = st.extra.pp.send) ∧
      (st'.extra.pp.send.isSome → st.extra.pp.send.isSome ∨
        (EphemeralBroadcastRestriction.leader st < st.nodes.length ∧
            st.nodes[EphemeralBroadcastRestriction.leader st]!.isSome)) ∧
      (st'.extra.pp.deadline.isSome →
        st.stable = true ∧ ¬ AllPreprepareDelivered st'.nodes ∧
        (st'.extra.pp.deadline = st.extra.pp.deadline ∨
          (st.time ≤ st'.extra.pp.deadline.get! + 1 ∧
            st'.extra.pp.deadline.get! ≤ st.time + st.delay))) ∧
      (st'.extra.pp.send.isNone → st.extra.pp.deadline.isNone →
          st'.extra.pp.deadline.isNone) := by
    intro hLR
    obtain ⟨a1, a2, a3, a4, -⟩ :=
      nextExtra_local_pp pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
      (fun ⟨h1', h2'⟩ => hLR ⟨hLRiff.1 h1', h2'⟩)
    rw [← hE] at a1 a2 a3 a4
    rw [← hN] at a3
    exact ⟨a1, a2, a3, a4⟩
  have hppx' : RetiringStep st tr ∧
      d = EphemeralBroadcastRestriction.leader st →
      st'.extra.pp.send = none ∧ st'.extra.pp.deadline = none :=
    fun ⟨h1', h2'⟩ => x1 ⟨hLRiff.2 h1', h2'⟩
  have hLnode : ∀ L, L < st.nodes.length ∧ st.nodes[L]!.isSome → L ≠ d →
      st'.nodes[L]! = st.nodes[L]! := fun L _ hne => by
    rw [hN]; exact nextNodes_getElem!_ne pcall crypto codec ctx0 st tr (some q)
        L (by rw [hb]; exact fun h => hne h.symm)
  have hlv := hvalid (EphemeralBroadcastRestriction.leader st)
  have hun : ∀ v, UnanimousPrepare st.nodes v →
      UnanimousPrepare st'.nodes v := by
    intro v hu i hi
    have hi' := (hvalid i).mp hi
    obtain ⟨h1', h2'⟩ := hu i hi'
    rw [hN, (F i hi').1 h1']
    exact ⟨h1', h2'⟩
  have hppl' : st'.extra.pp.send.isSome → LeaderOkC st' := by
    intro h
    by_cases hLR : RetiringStep st tr ∧
        d = EphemeralBroadcastRestriction.leader st
    · rw [(hppx' hLR).1] at h; simp at h
    obtain ⟨a1, a2, -, -⟩ := hppx hLR
    have hhon : EphemeralBroadcastRestriction.leader st < st.nodes.length ∧
        st.nodes[EphemeralBroadcastRestriction.leader st]!.isSome := by
      rcases a2 h with h' | h'
      · exact ⟨(h1.ppSendLeader h').1, (h1.ppSendLeader h').2.1⟩
      · exact h'
    have hppr :
        st'.nodes[EphemeralBroadcastRestriction.leader st]!.get!.pp.retired =
        st.nodes[EphemeralBroadcastRestriction.leader st]!.get!.pp.retired := by
      by_cases hdl : d = EphemeralBroadcastRestriction.leader st
      · subst hdl
        have hrs : ¬ RetiringStep st tr := fun h' => hLR ⟨h', rfl⟩
        rw [hN]; exact (hdnr hrs).1
      · rw [hLnode _ hhon (fun h' => hdl h'.symm)]
    refine
        ⟨by rw [hL, hlen]; exact hhon.1, by
             rw [hL, hN, nextNodes_isSome]; exact hhon.2, ?_⟩
    rw [hL, hppr]
    by_cases hs0 : st.extra.pp.send.isSome
    · exact (h1.ppSendLeader hs0).2.2
    ·
      intro hret
      have hdl : d = EphemeralBroadcastRestriction.leader st := by
        by_contra hne
        exact hs0 (by rw [← x2 (Or.inl hne)]; exact h)
      subst hdl
      have hrs : ¬ RetiringStep st tr := fun h' => hLR ⟨h', rfl⟩
      obtain ⟨t, ht'⟩ :=
        retired_timeout st tr (EphemeralBroadcastRestriction.leader st)
        c l hlatch hb hd (by unfold RetiredAt; exact Or.inl hret) hrs
      exact hs0 (by rw [← x2 (Or.inr ⟨⟨t, ht'⟩, hrs⟩)]; exact h)
  have hctx : match tr.base with
      | .local_ _ ctx _ =>
        AbstractEphemeralBroadcast.ValidContextExtra
          (ProofBuilder.semiInterpretStateExtra codec
            interpretExtraState interpretNode st).extra ctx.unseal_ ∧
        AbstractEphemeralBroadcast.ValidContextNodes
          (ProofBuilder.semiInterpretStateExtra codec
            interpretExtraState interpretNode st).nodes ctx.unseal_
      | .global _ => True := by
    rw [hb]
    exact broadcastContextStep_local hbcs hb hd
  obtain ⟨hvpp, hvp⟩ :=
    concrete_validContext pcall0 crypto cparams codec st tr q
    (EnumeratedNetwork.transitionEvent crypto tr.base) (by rw [hb]; trivial) hctx
  simp only [hb] at hvpp hvp
  have hcs := vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l
      hlatch h2 hb
  have hcs3 := hcs.2 hvp
  have hcs3' := hcs3
  rw [cNodeAt_local st tr d c l hb hd] at hcs3'
  have c4 := nextExtra_local_vote_c pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at c4
  have hlok := leaderOkC_next pcall crypto codec ctx0 st tr (some q) hq
  have hccs : (computeCommitSend st.nodes).isSome →
      computeCommitSend st'.nodes = computeCommitSend st.nodes :=
    computeCommitSend_next pcall crypto codec ctx0 st tr (some q)
      (fun i hi hn hs' => (F i ⟨hi, hn⟩).2.1 hs')
  have hsend' : st'.extra.pp.send.isSome → LeaderOkC st ∧
      st.extra.pp.send.isSome ∧
      st'.extra.pp.send = st.extra.pp.send ∨ LeaderOkC st ∧
        st.extra.pp.send.isNone := by
    intro h
    obtain ⟨hlc, hsnd⟩ := hlok (hppl' h)
    by_cases hs0 : st.extra.pp.send.isSome
    · exact Or.inl ⟨hlc, hs0, hsnd hs0⟩
    · exact Or.inr ⟨hlc, by simpa using hs0⟩
  refine ⟨hni', by rw [hppP, hpP]; exact h1.ppPView, by rw [hppP, hcP];
                                                         exact h1.ppCView,
    hppl', fun h => ?_, fun h => ?_, fun h => ?_, by rw [hsm']; exact h1.honest,
    fun h => ?_, fun h => ?_, fun h => ?_, ?_, fun hcd => ?_⟩
  ·
    rw [hL, hlv] at h
    obtain ⟨hn, hl⟩ := h
    by_cases hLR : RetiringStep st tr ∧
        d = EphemeralBroadcastRestriction.leader st
    · rw [(hppx' hLR).2]; rfl
    obtain ⟨a1, -, -, a4⟩ := hppx hLR
    have hold : st.extra.pp.send.isNone := by
      cases hs0 : st.extra.pp.send with
      | none => rfl
      | some _ => rw [a1 (by simp [hs0]), hs0] at hn; simp at hn
    exact a4 hn (h1.ppNoSendDeadline ⟨hold, hl⟩)
  ·
    rw [hL, hlen] at h; rw [hL]
    obtain ⟨hl1, hl2, hr'⟩ := h
    replace hl2 : st.nodes[EphemeralBroadcastRestriction.leader st]!.isSome := by rw [hN,
                                                                                      nextNodes_isSome] at hl2; exact hl2
    have hhon : EphemeralBroadcastRestriction.leader st < st.nodes.length ∧
        st.nodes[EphemeralBroadcastRestriction.leader st]!.isSome := ⟨hl1, hl2⟩
    by_cases hdl : d = EphemeralBroadcastRestriction.leader st
    · subst hdl
      by_cases hrs : RetiringStep st tr
      · obtain ⟨-, hpp2, hp', hc'⟩ := hdr hrs
        have e : st'.nodes[EphemeralBroadcastRestriction.leader
            st]!.get!.pp.retired =
            (st.nodes[EphemeralBroadcastRestriction.leader
                st]!.get!.pp.retired || (decide
                (EphemeralBroadcastRestriction.leader st =
                EphemeralBroadcastRestriction.leader st) &&
                st.extra.pp.send.isSome)) := by
          rw [hN]; exact hpp2
        rw [e]
        by_cases hr0 :
            RetiredAt st.nodes[EphemeralBroadcastRestriction.leader st]!.get!
        · rw [h1.leaderRetired ⟨hl1, hl2, hr0⟩]; rfl
        ·
          have hlc : LeaderOkC st := ⟨hl1, hl2, fun h' => hr0 (Or.inl h')⟩
          by_cases hsend : st.extra.pp.send.isSome
          · rw [hsend]; simp
          exfalso
          have hr'' : RetiredAt ((nextNodes crypto codec ctx0 pcall st tr
              (some q))[EphemeralBroadcastRestriction.leader st]!.get!) := by
            rw [← hN]; exact hr'
          unfold RetiredAt at hr'' hr0
          rw [hpp2, hp', hc'] at hr''
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              not_or] at hr'' hr0
          obtain ⟨n1, n2, n3⟩ := hr0
          have hni0 := h1.nodes (EphemeralBroadcastRestriction.leader st) hd
          rcases hr'' with (h' | ⟨-, h'⟩) | (h' | h') | (h' | h')
          · exact n1 h'
          · exact hsend h'
          · exact n2 h'
          · exact hsend (hni0.pSendProposed ⟨h', hlc⟩)
          · exact n3 h'
          ·
            obtain ⟨hps, -⟩ := hni0.cSendQuorum h'
            obtain ⟨k, hk, hkn, hks⟩ :=
                computePrepareSend_isSome_node st.nodes hps
            have hkp : st.nodes[k]!.get!.p.send.isSome := by rw [hks]; exact hps
            exact hsend ((h1.nodes k ⟨hk, hkn⟩).pSendProposed ⟨hkp, hlc⟩)
      · rw
            [show st'.nodes[EphemeralBroadcastRestriction.leader
              st]!.get!.pp.retired =
              st.nodes[EphemeralBroadcastRestriction.leader
              st]!.get!.pp.retired by
          rw [hN]; exact (hdnr hrs).1]
        have hr0 : RetiredAt
            st.nodes[EphemeralBroadcastRestriction.leader st]!.get! := by
          have := (F (EphemeralBroadcastRestriction.leader st) hd).2.2.2 hrs
          rw [← hN] at this
          exact this.1 hr'
        exact h1.leaderRetired ⟨hl1, hl2, hr0⟩
    · rw [hLnode _ hhon (fun h' => hdl h'.symm)] at hr' ⊢
      exact h1.leaderRetired ⟨hl1, hl2, hr'⟩
  ·
    rw [hD, ht, hst]
    by_cases hLR : RetiringStep st tr ∧
        d = EphemeralBroadcastRestriction.leader st
    · rw [(hppx' hLR).2] at h; simp at h
    obtain ⟨-, -, a3, -⟩ := hppx hLR
    obtain ⟨e1', e2', e3'⟩ := a3 h
    rcases e3' with e3' | e3'
    · rw [e3'] at h ⊢
      obtain ⟨f1, f2, -, -⟩ := h1.ppDeadline h
      exact ⟨f1, f2, e1', e2'⟩
    · exact ⟨e3'.1, e3'.2, e1', e2'⟩
  ·
    rw [hD, ht]
    by_cases hrs : RetiringStep st tr
    · have hdl := e4 hrs h
      rw [hdl] at h ⊢
      obtain ⟨f1, f2, -, f4, f5⟩ := h1.pDeadline h
      refine ⟨f1, f2, hppdel' ⟨hni', by rw [hdl]; exact h⟩, by
          rw [hcps f4]; exact f4, ?_⟩
      rw [hcps f4]; exact hun _ f5
    · have hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
          (transition2 crypto codec tr ctx0 (some q)) := fun h' =>
          hrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h')
      obtain ⟨-, b3, -⟩ := nextExtra_local_p pcall crypto codec ctx0 st tr q
        (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd hnr2
      rw [← hE, ← hN] at b3
      obtain ⟨g1, g2, g3⟩ := b3 h
      refine ⟨?_, ?_, hppdel' ⟨hni', h⟩, g1, g2⟩
      · rcases g3 with ⟨f1, f2⟩ | ⟨f1, -⟩
        · rw [f2]; exact (h1.pDeadline f1).1
        · unfold Time at *; omega
      · rcases g3 with ⟨f1, f2⟩ | ⟨-, f2 | ⟨f3, f4⟩⟩
        · rw [f2]; exact (h1.pDeadline f1).2.1
        · exact f2
        · have := (h1.pDeadline f3).2.1; unfold Time at *; omega
  ·
    by_cases hrs : RetiringStep st tr
    · exfalso
      have := h d ((hvalid d).mpr hd)
      rw [hN, (hdr hrs).2.2.1] at this
      simp at this
    · have hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
          (transition2 crypto codec tr ctx0 (some q)) := fun h' =>
          hrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h')
      obtain ⟨b2, -, -⟩ := nextExtra_local_p pcall crypto codec ctx0 st tr q
        (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd hnr2
      rw [← hE, ← hN] at b2
      simp [b2 h]
  ·
    by_cases hLR : RetiringStep st tr ∧
        d = EphemeralBroadcastRestriction.leader st
    · rw [(hppx' hLR).2]; rfl
    obtain ⟨-, -, a3, -⟩ := hppx hLR
    cases hdl : st'.extra.pp.deadline with
    | none => rfl
    | some _ => exact absurd h (a3 (by simp [hdl])).2.1
  · intro id hid
    have hid' : id < st.nodes.length ∧ st.nodes[id]!.isSome := by
      rw [hN] at hid
      exact ⟨by rw [nextNodes_length] at hid; exact hid.1,
        by rw [nextNodes_isSome] at hid; exact hid.2⟩
    have hold := h1.ctxNodes id hid'
    have hniid := h1.nodes id hid'
    have hni'id := hni' id hid
    rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
        id with he | ⟨c', l', hb', -, -, he⟩
    ·
      rw [← hN] at he
      rw [he] at hni'id ⊢
      have hret' := (F id hid').2.2.1
      refine ⟨fun ⟨hs', hr⟩ => ?_, fun hr => ?_, hold.retiredNoCert,
          fun ⟨hl, hs', hp⟩ => ?_⟩
      · rcases hsend' hs' with ⟨-, hs0, hsnd⟩ | ⟨hlc, hs0⟩
        · rw [hsnd]; exact hold.ppRecvProposal ⟨hs0, hr⟩
        · have := hniid.ppRecvSend ⟨hr, hlc⟩
          rw [Option.isNone_iff_eq_none] at hs0; rw [hs0] at this; simp at this
      · obtain ⟨o1, o2⟩ := hold.cRecvQuorum hr
        rw [hccs o1]; exact ⟨o1, o2⟩
      · obtain ⟨hlc, hsnd⟩ := hlok hl
        have hs0 := hniid.pSendProposed ⟨hp, hlc⟩
        rw [hsnd hs0]; exact hold.pSendProposal ⟨hlc, hs0, hp⟩
    ·
      rw [hb] at hb'
      cases hb'
      have he' := he
      rw [← hN] at he
      by_cases hrs : RetiringStep st tr
      ·
        obtain ⟨hpp1, -, hp', hc'⟩ := hdr hrs
        have hn' : st'.nodes[d]!.get! =
            (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! := by
          rw [hN]
        rw [hn']
        refine ⟨fun ⟨_, hr⟩ => ?_, fun hr => ?_,
            fun _ => by rw [hc']; rfl, fun ⟨hl, hs', hp⟩ => ?_⟩
        · rw [hpp1] at hr; simp at hr
        · rw [hc'] at hr; simp at hr
        · rw [hp'] at hp ⊢
          obtain ⟨hlc, hsnd⟩ := hlok hl
          have hs0 := hniid.pSendProposed ⟨hp, hlc⟩
          rw [hsnd hs0]; exact hold.pSendProposal ⟨hlc, hs0, hp⟩
      have hnr1 : ¬ AbstractPreprepare.Retiring st.time
          (transition1 crypto codec tr ctx0 (some q)) := fun h =>
          hrs ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h)
      have hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
          (transition2 crypto codec tr ctx0 (some q)) := fun h =>
          hrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h)
      have hnr3 : ¬ AbstractEphemeralVote.Retiring st.time
          (transition3 crypto codec tr ctx0 (some q)) := fun h =>
          hrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
      have hretiff := (F d hd).2.2.2 hrs
      have hTO : RetiredAt st.nodes[d]!.get! →
          (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get!.p =
            st.nodes[d]!.get!.p := by
        intro hr
        obtain ⟨t, ht'⟩ := retired_timeout st tr d c l hlatch hb hd hr hrs
        subst ht'
        exact (nextNodes_dest_timeout pcall crypto codec ctx0 st tr q d c
            t hb hd hrs).2.1
      rw [he', Option.get!_some] at hretiff hTO
      dsimp only at hTO
      rw [he] at hni'id ⊢
      simp only [Option.get!_some] at hni'id ⊢
      have ca : st'.extra.pp.send.isSome ∧
          (AbstractPreprepare.nextNodeLocal crypto codec pcall.pp
          st.extra.pp (decide (LeaderOkC st)) (leader st) st.time
          (transition1 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.pp).recv.isSome →
          st'.extra.pp.send.get!.1 =
            (AbstractPreprepare.nextNodeLocal crypto codec pcall.pp
          st.extra.pp (decide (LeaderOkC st)) (leader st) st.time
          (transition1 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.pp).recv.get!.1 := by
        rintro ⟨hs', hr⟩
        rcases preprepare_nextNodeLocal_cases crypto codec pcall.pp
          st.extra.pp (decide (LeaderOkC st)) (leader st) st.time
          (transition1 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.pp hnr1 with
          hpp | ⟨hr0, d1, ctx1, l1, msg, sigs, hb1, -, hacc, hrec⟩
        · rw [hpp] at hr ⊢
          rcases hsend' hs' with ⟨-, hs0, hsnd⟩ | ⟨hlc, hs0⟩
          · rw [hsnd]; exact hold.ppRecvProposal ⟨hs0, hr⟩
          · have := hniid.ppRecvSend ⟨hr, hlc⟩
            rw [Option.isNone_iff_eq_none]
                at hs0; rw [hs0] at this; simp at this
        · have hlokc := hacc.2.2.2.2.2
          rcases hsend' hs' with ⟨hlc, hs0, hsnd⟩ | ⟨hlc, hs0⟩
          · obtain ⟨-, hdec⟩ := hlokc (decide_eq_true hlc)
            rw [hrec, hsnd]
            simp only [Option.get!_some]
            rw [transition1_local crypto codec tr ctx0 q d c l hb] at hb1
            obtain ⟨l2, hl2, -⟩ :=
              lockstep1_local codec d (EphemeralBroadcastImplementation.context
              codec (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
            rw [hl2] at hb1
            simp only [EnumeratedNetwork.Transition.local_.injEq] at hb1
            obtain ⟨-, rfl, -⟩ := hb1
            rw [hdec]
            exact (hvpp hs0).2
          · obtain ⟨hx, -⟩ := hlokc (decide_eq_true hlc)
            rw [Option.isNone_iff_eq_none] at hs0; rw [hs0] at hx; simp at hx
      refine ⟨ca, fun hr => ?_, fun hr => ?_, fun ⟨hl, hs', hp⟩ => ?_⟩
      · rcases vote_nextNodeLocal_recv_cases pcall.c crypto
          (AbstractProtocol3.codec3 codec)
          (computeCommitSend st.nodes) st.extra.c st.nodes.length st.time
          (transition3 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.c
            hnr3 hcs3' with
          hrc | ⟨-, hcs0, cert, hrc⟩
        · rw [hrc] at hr ⊢
          obtain ⟨o1, o2⟩ := hold.cRecvQuorum hr
          rw [hccs o1]; exact ⟨o1, o2⟩
        · rw [hrc, hccs hcs0]
          exact ⟨hcs0, rfl⟩
      ·
        have hr0 := hretiff.1 hr
        rcases vote_nextNodeLocal_recv_char pcall.c crypto
          (AbstractProtocol3.codec3 codec)
          (computeCommitSend st.nodes) st.extra.c st.nodes.length st.time
          (transition3 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.c
            hnr3 with
          hrc | ⟨-, d', ctx', cr, src, lmsg, ps, hb3, -⟩
        · rw [hrc]; exact hold.retiredNoCert hr0
        · exfalso
          obtain ⟨t, ht'⟩ := retired_timeout st tr d c l hlatch hb hd hr0 hrs
          subst ht'
          rw [transition3_local crypto codec tr ctx0 q d c _ hb] at hb3
          simp [AbstractProtocol3.lockstep3] at hb3
      ·
        obtain ⟨hlc, hsnd⟩ := hlok hl
        by_cases h0 : st.nodes[d]!.get!.p.send.isSome
        · have hps := vote_nextNodeLocal_send pcall.p crypto
            (AbstractProtocol3.codec2 codec)
            (computePrepareSend st.nodes) st.extra.p st.nodes.length
              st.time (transition2 crypto codec tr ctx0 (some q)) _ h0
          rw [hps] at hp ⊢
          have hs0 := hniid.pSendProposed ⟨hp, hlc⟩
          rw [hsnd hs0]; exact hold.pSendProposal ⟨hlc, hs0, hp⟩
        · have hnr0 : ¬ RetiredAt st.nodes[d]!.get! := by
            intro hr; rw [hTO hr] at hp; exact h0 hp
          have hnr' : ¬ RetiredAt (⟨_, _, _⟩ : Node) :=
              fun h => hnr0 (hretiff.1 h)
          obtain ⟨hpr, hpv⟩ := hni'id.pSendRecv hnr' hp
          rw [hpv, ca ⟨hs', hpr⟩]
  ·
    by_cases hrs : RetiringStep st tr
    · have hdl' := c4 hrs hcd
      rw [hdl'] at hcd ⊢
      obtain ⟨f1, f2, -, f4, f5⟩ := h1.cDeadline hcd
      refine ⟨by rw [ht]; exact f1, by rw [ht, hD]; exact f2,
        reachable_invar_next_prepare_delivered pcall0 crypto cparams
                                        codec st tr (some q) h1.cDeadline h2
                                          ⟨hni', by rw [hdl']; exact hcd⟩,
        by rw [hccs f4]; exact f4, ?_⟩
      rw [hccs f4]
      intro i hi
      have hi' : i < st.nodes.length ∧ st.nodes[i]!.isSome := by
        rw [hN] at hi
        exact
            ⟨by rw [nextNodes_length]
                 at hi; exact hi.1, by rw [nextNodes_isSome] at hi; exact hi.2⟩
      obtain ⟨g1, g2⟩ := f5 i hi'
      rw [hN, (F i hi').2.1 g1]
      exact ⟨g1, g2⟩
    · have hnr3 : ¬ AbstractEphemeralVote.Retiring st.time
          (transition3 crypto codec tr ctx0 (some q)) := fun h' =>
          hrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h')
      obtain ⟨-, c3, -⟩ := nextExtra_local_c pcall crypto codec ctx0 st tr q
        (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd hnr3
      rw [← hE, ← hN] at c3
      obtain ⟨e1, e2, e3⟩ := c3 hcd
      refine
        ⟨?_, ?_, reachable_invar_next_prepare_delivered pcall0 crypto cparams
        codec st tr (some q)
        h1.cDeadline h2 ⟨hni', hcd⟩, e1, e2⟩
      · rw [ht]
        rcases e3 with ⟨f1, f2⟩ | ⟨f1, -⟩
        · rw [f2]; exact (h1.cDeadline f1).1
        · unfold Time at *; omega
      · rw [ht, hD]
        rcases e3 with ⟨f1, f2⟩ | ⟨-, f2 | ⟨f3, f4⟩⟩
        · rw [f2]; exact (h1.cDeadline f1).2.1
        · exact f2
        · have := (h1.cDeadline f3).2.1; unfold Time at *; omega

theorem computeSendBy_unanimous (f : Node → Option ViewValue)
    (nodes : List (Option Node)) (v : ViewValue)
    (hall : ∀ i, i < nodes.length → nodes[i]!.isSome →
        f nodes[i]!.get! = some v)
    (hpos : Partition.count (AbstractEphemeralBroadcast.seqHonest nodes) > 0) :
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
      AbstractEphemeralBroadcast.seqHonest nodes := by
    apply List.ext_getElem
    · simp [SpecLibrary.seqMatch, hlen, AbstractEphemeralBroadcast.seqHonest,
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
    simpa [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes] using hid0
  have hn0 : nodes[id0]!.isSome := by
    simp only [seqHonest_eq_gen, Dafny.Seq.getElem_gen, Fin.getElem_fin] at hh
    rw [getElem!_pos nodes id0 hid0']; exact hh
  have hs0 : sends[id0]! =
      some v := by rw [hsat id0 hid0']; simp only [hn0, ↓reduceIte]
  set hm := SpecLibrary.honestMajorities
    (Partition.count (AbstractEphemeralBroadcast.seqHonest nodes))
      sends with hhm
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

theorem allPreprepareDelivered_unanimous {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)

    (h1 : Invar crypto codec st)
    (h2 : InterpretProtocolStableNodes st.nodes)
    (h4 : AllPreprepareDelivered st.nodes)
    (h5 : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) :
    let psend := computePrepareSend st.nodes
    psend.isSome ∧ UnanimousPrepare st.nodes psend.get! := by
  intro psend
  have hni := h1.nodes
  have hlok : LeaderOkC st := by
    refine ⟨h5.1, h5.2, fun hr => ?_⟩
    have := ((hni _ h5).retiredReset
        (by unfold RetiredAt; exact Or.inl (by simpa using hr))).1
    have h4' := h4 _ h5
    simp_all
  have hsend : st.extra.pp.send.isSome := (hni _ h5).ppRecvSend ⟨h4 _ h5, hlok⟩
  have hall : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.p.send = some st.extra.pp.send.get!.1 := by
    intro i hi hn
    have hr := h4 i ⟨hi, hn⟩
    rw [(h2 i ⟨hi, hn⟩).1 hr,
        (h1.ctxNodes i ⟨hi, hn⟩).ppRecvProposal ⟨hsend, hr⟩]
  have hps : psend = some st.extra.pp.send.get!.1 :=
    computeSendBy_unanimous (·.p.send) st.nodes _ hall h1.honest
  rw [hps]
  refine ⟨rfl, fun i hi => ?_⟩
  rw [hall i hi.1 hi.2]
  exact ⟨rfl, rfl⟩

theorem nextCommitDeadline_some {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)

    (hbcs : BroadcastContextStep codec st tr)
    (h2 :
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
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)

    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : match tr.base with | .local_ _ ctx _ => ¬ ctx.checkTimedOut
                              () | .global _ => True)
    (h5 : Sane st)
    (h6 : InterpretProtocolStable st)

    (h7 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True) :

    let pcall := applyCodec pcall0 codec
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    st'.extra.c.pstable ∧
    InterpretProtocolStableNodes st'.nodes ∧
    AllPrepareDelivered st'.nodes ∧
    ¬ AllCommitDelivered st'.nodes
    →
    st'.extra.c.deadline.isSome := by
  intro pcall spec1 spec2 spec3 ctx0 st' hpre
  obtain ⟨hps', hstab', hpd', hncd'⟩ := hpre
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h3; exact h3.elim
  have hd : d < st.nodes.length ∧ st.nodes[d]!.isSome := by
    have := h7; rw [hb] at this; exact this
  have hto : ¬ c.checkTimedOut () := by have := h4; rw [hb] at this; exact this
  obtain ⟨q, hq, hq1, hq2, hq3⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hni := h5.nodes
  have hsm := h5.honest
  have hdl := h5.cDeadline
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hqs
  have hinv' : Invar crypto codec st' :=
    reachable_invar_next pcall0 crypto cparams codec st tr (some q)
    h5 hbcs h2
  have hlenN := nextNodes_length pcall crypto codec ctx0 st tr (some q)
  have hnrs : ¬ RetiringStep st tr := by
    intro hr
    have hp := hpd' d (by
      refine ⟨?_, ?_⟩
      · show d < (next pcall crypto codec ctx0 st tr (some q)).nodes.length
        rw [(next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1, hlenN];
            exact hd.1
      · show (next pcall crypto codec ctx0 st tr (some q)).nodes[d]!.isSome
        rw [(next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1,
            nextNodes_isSome]; exact hd.2)
    have e := ((nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l
        hb hd).1 hr).2.2.1
    have h0 :
        (next pcall crypto codec ctx0 st tr (some q)).nodes[d]!.get!.p.recv =
        none := by
      rw [(next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1, e]
    have hp' : (next pcall crypto codec ctx0 st tr
        (some q)).nodes[d]!.get!.p.recv.isSome := hp
    rw [h0] at hp'; exact absurd hp' (by simp)
  have hnret : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome →
      ¬ RetiredAt st.nodes[i]!.get! := by
    intro i hi hr
    have hi'' : i < (next pcall crypto codec ctx0 st tr (some q)).nodes.length ∧
        (next pcall crypto codec ctx0 st tr (some q)).nodes[i]!.isSome := by
      rw [(next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1, hlenN,
          nextNodes_isSome]
      exact hi
    have hr' : RetiredAt
        (next pcall crypto codec ctx0 st tr (some q)).nodes[i]!.get! := by
      rw [(next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1]; exact
          (F i hi).2.2.1 hr
    have := ((hinv'.nodes i hi'').retiredReset hr').2.2
    have h' := hpd' i hi''
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at h'; simp at h'
  have hlive : InterpretProtocolStableLive st := by
    rcases h6 with ⟨i, hi1, hi2, hi3⟩ | h6
    · exact absurd hi3 (hnret i ⟨hi1, hi2⟩)
    · exact h6
  obtain ⟨-, -, -, hstab, hc5⟩ := hlive
  have hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  have hnr3 : ¬ AbstractEphemeralVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  obtain ⟨-, hvp⟩ := concrete_validContext pcall0 crypto cparams codec st tr q
    (EnumeratedNetwork.transitionEvent crypto tr.base) (by rw [hb]; trivial)
    (by rw [hb]; exact broadcastContextStep_local hbcs hb hd)
  simp only [hb] at hvp
  have hcs := vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l
      hbcs.1 h2 hb
  have hcs2 := hcs.1
  have hcs3 := hcs.2 hvp
  rw [pNodeAt_local st tr d c l hb hd] at hcs2
  rw [cNodeAt_local st tr d c l hb hd] at hcs3
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  have hEc := congrArg JoinProgram3.X3.c
    (nextExtra_local pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd)
  rw [← hE] at hEc
  dsimp only at hEc
  rw [← hN] at hEc
  show st'.extra.c.deadline.isSome
  rw [hEc] at hps' ⊢
  have hlen' : st'.nodes.length = st.nodes.length := by
    rw [hN]; exact nextNodes_length pcall crypto codec ctx0 st tr (some q)
  have hvalid : ∀ i, (i < st'.nodes.length ∧ st'.nodes[i]!.isSome) ↔
      (i < st.nodes.length ∧ st.nodes[i]!.isSome) := by
    intro i; rw [hlen', hN, nextNodes_isSome]
  have hsend' : ∀ v, (∀ i, i < st'.nodes.length → st'.nodes[i]!.isSome →
      st'.nodes[i]!.get!.c.send = some v) →
      (if (computeCommitSend st'.nodes).isSome ∧
        UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get!
        then computeCommitSend st'.nodes else none).isSome := by
    intro v hall
    have hpos :
        Partition.count (AbstractEphemeralBroadcast.seqHonest st'.nodes) >
        0 := by
      rw [show AbstractEphemeralBroadcast.seqHonest st'.nodes =
        AbstractEphemeralBroadcast.seqHonest st.nodes from
          seqHonest_next pcall crypto codec ctx0 st tr (some q)]
      exact hsm
    have hcv : computeCommitSend st'.nodes = some v := by
      rw [computeCommitSend_by]
      exact computeSendBy_unanimous (·.c.send) st'.nodes v hall hpos
    have hu : UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get! := by
      intro i hi
      rw [hall i hi.1 hi.2, hcv]
      exact ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨by rw [hcv]; rfl, hu⟩, hcv]; rfl
  have hdel : decide (AllCommitDelivered st'.nodes) =
      false := by simpa using hncd'
  by_cases hA : AllPrepareDelivered st.nodes
  ·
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
        exact vote_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ hnr3 (hall _ hi')
    have hcd := hc5 ⟨hA, hncd⟩
    obtain ⟨-, -, -, hcs0, hcu⟩ := hdl hcd
    have hsend : (if (computeCommitSend st.nodes).isSome ∧
        UnanimousCommit st.nodes (computeCommitSend st.nodes).get!
        then computeCommitSend st.nodes else none) =
          computeCommitSend st.nodes :=
      ite_eq_left ⟨hcs0, hcu⟩
    refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _
      (decide_eq_false hnr3) hps' ?_ hdel ?_
    · apply hsend' (computeCommitSend st.nodes).get!
      intro i hi hn
      have hi' := (hvalid i).mp ⟨hi, hn⟩
      obtain ⟨hs, hv⟩ := hcu i hi'
      rw [hN, (F i hi').2.1 hs]
      rw [← hv]; exact (Option.some_get! _ hs).symm
    · left; rw [hsend]; exact ⟨hcs0, hcd⟩
  ·
    have hsend : (if (computeCommitSend st.nodes).isSome ∧
        UnanimousCommit st.nodes (computeCommitSend st.nodes).get!
        then computeCommitSend st.nodes else none) = none := by
      apply ite_eq_right
      rintro ⟨-, hcu⟩
      apply hA
      intro i hi
      exact ((hni i hi).cSendRecv (hnret i hi) (hcu i hi).1).1
    refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _
      (decide_eq_false hnr3) hps' ?_ hdel ?_
    · apply hsend' (computePrepareSend st.nodes).get!
      intro i hi hn
      have hi' := (hvalid i).mp ⟨hi, hn⟩
      have hpr' := hpd' i ⟨hi, hn⟩
      have hold : st.nodes[i]!.get!.p.recv.isSome → st.nodes[i]!.get!.c.send =
            some (computePrepareSend st.nodes).get! := by
        intro hr
        rw [(hstab i hi').2 hr, ← ((hni i hi').pRecvQuorum hr).2]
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
        by_cases hr : st.nodes[i]!.get!.p.recv.isSome
        · rw [vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ (by rw [hold hr]; rfl)]
          exact hold hr
        · have hr0 : st.nodes[i]!.get!.p.recv = none := by simpa using hr
          obtain ⟨msg, sigs, he', hacc⟩ :=
            prepare_receive_fresh_dest pcall0 crypto codec ctx0 st tr q
            i c l hb hnr2 hcs2 hr0 hpr'
          have hc0 : st.nodes[i]!.get!.c.send = none := by
            cases hcx : st.nodes[i]!.get!.c.send with
            | none => rfl
            | some _ =>
              have := ((hni i hi').cSendRecv (hnret i hi') (by rw [hcx]; rfl)).1
              rw [hr0] at this; exact absurd this (by simp)
          exact commit_send_dest pcall0 crypto codec ctx0 st tr q i c l hb hnr3
            (fun h' => hnret i hi' (Or.inr (Or.inl h'))) hd hq1 hq2 msg sigs
            he' hacc hto hc0
    · right; rw [hsend]; rfl
end EphemeralBroadcastRestriction
