import Lib4H.RClients.Interpretation
import Lib4H.RClients.Codec
import Framework.Std.Lemmas
import Framework.Netaux.NetworkSimplificationProof
import Framework.Netaux.NodeNetwork
import Framework.Link.Spec
import Framework.Link.AbstractProof
import Framework.Link.Reduction
import Framework.Linkaux.OkFrom

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewProof Value)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace RClientsRemoveNetwork

abbrev program : NetworkAbstraction.Program RClientsAPI.Parameters
    RClientsImplementation.Node RClientsImplementation.Message
    RClientsAPI.Context :=
  ProofBuilder.networkProgram RClientsImplementation.leaf

theorem program_handle (codec : Codec.Bytes RClientsImplementation.Message)
    (node : RClientsImplementation.Node)
    (input : Runtime.Input Buffer RClientsAPI.Context LazySignature) :
    (ProgramCodec.program program codec).handle node input =
      RClientsImplementation.handleHelper codec node
        (input.atNodes node.params.dir) := rfl

theorem mem_nodeTransmit (d : Runtime.Directory.Indexed) (buf : Buffer)
    (i : NodeID) (msg : Runtime.Message) (sigs : List LazySignature)
    (tx : EnumeratedNetwork.Transmission) :
    tx ∈ EnumeratedNetwork.nodeTransmit d buf i msg sigs ↔
      tx ∈ buf ∨ (i < d.size ∧ tx = ⟨d.address! i, msg, sigs⟩) := by
  unfold EnumeratedNetwork.nodeTransmit EnumeratedNetwork.transmit
  split <;> simp_all [or_comm]

def RelayTx (codec : Codec.Bytes RClientsImplementation.Message)
    (node : RClientsImplementation.Node) (expected : RClientsAPI.ExpectedQ)
    (view : View) (key : Key) (tx : EnumeratedNetwork.Transmission) : Prop :=
  node.held.contains key = true ∧ key.2 = expected key.1 ∧
  RClientsImplementation.leaderOf node view ≠ node.params.id ∧
  RClientsImplementation.leaderOf node view < node.params.dir.size ∧
  tx = ⟨node.params.dir.address! (RClientsImplementation.leaderOf node view),
    codec.enc (.relay (node.held.get! key).2), []⟩

theorem mem_relayHeld (codec : Codec.Bytes RClientsImplementation.Message)
    (node : RClientsImplementation.Node)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (ht : sys.transmit = EnumeratedNetwork.nodeTransmit node.params.dir)
    (expected : RClientsAPI.ExpectedQ) (view : View) (buf : Buffer) (i : Nat)
    (tx : EnumeratedNetwork.Transmission) :
    tx ∈ RClientsImplementation.relayHeld codec node sys buf expected view i ↔
      tx ∈ buf ∨ ∃ j, i ≤ j ∧ ∃ hj : j < node.arrivals.length,
        RelayTx codec node expected view (node.arrivals[j]'hj) tx := by
  induction hk : node.arrivals.length - i using Nat.strong_induction_on
    generalizing i buf with
  | _ k ih =>
    rw [RClientsImplementation.relayHeld]
    by_cases hi : i ≥ node.arrivals.length
    · simp only [hi, ↓reduceDIte]
      constructor
      · exact Or.inl
      · rintro (h | ⟨j, hj1, hj2, -⟩)
        · exact h
        · exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hi hj1) hj2)
            (Nat.lt_irrefl _)
    · simp only [hi, ↓reduceDIte]
      rw [ih (node.arrivals.length - (i + 1)) (by omega) _ (i + 1) rfl]
      have hcur : tx ∈ (if (node.held.contains (node.arrivals[i]'(by omega)) &&
            (node.arrivals[i]'(by omega)).2 ==
              expected (node.arrivals[i]'(by omega)).1 &&
            RClientsImplementation.leaderOf node view != node.params.id) =
              true then
          sys.transmit buf (RClientsImplementation.leaderOf node view)
            (codec.enc (.relay (node.held.get!
              (node.arrivals[i]'(by omega))).2)) []
        else buf) ↔ tx ∈ buf ∨
          RelayTx codec node expected view (node.arrivals[i]'(by omega)) tx :=
        by
        unfold RelayTx
        split
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
          rw [ht, mem_nodeTransmit]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hc.1.1, hc.1.2, hc.2, h1, h2⟩
          · rintro (h | ⟨-, -, -, h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨h1, h2⟩
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
            not_and] at hc
          constructor
          · exact Or.inl
          · rintro (h | ⟨h1, h2, h3, -⟩)
            · exact h
            · exact absurd h3 (hc ⟨h1, h2⟩)
      rw [hcur]
      constructor
      · rintro ((h | h) | ⟨j, hj1, hj2, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, Nat.le_refl _, _, h⟩
        · exact Or.inr ⟨j, Nat.le_of_succ_le hj1, hj2, h3⟩
      · rintro (h | ⟨j, hj1, hj2, h3⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_eq_of_le hj1 with hj1 | rfl
          · exact Or.inr ⟨j, hj1, hj2, h3⟩
          · exact Or.inl (Or.inr h3)

theorem mem_admit (codec : Codec.Bytes RClientsImplementation.Message)
    (node : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Buffer RClientsAPI.Context LazySignature)
    (ht : rt.sys.transmit = EnumeratedNetwork.nodeTransmit node.params.dir)
    (expected : RClientsAPI.ExpectedQ) (buf : Buffer)
    (tx : EnumeratedNetwork.Transmission) :
    tx ∈ (RClientsImplementation.admit_ codec node rt expected buf).2 ↔
      tx ∈ buf ∨ ∃ key val proof,
        RClientsImplementation.candidate codec node rt.evt rt.ctx.incoming
          rt.ctx.readRequest expected rt.ctx.wellformed =
            some (key, val, proof) ∧
        RClientsImplementation.leaderOf node (rt.ctx.curView ()) ≠
          node.params.id ∧
        RClientsImplementation.leaderOf node (rt.ctx.curView ()) <
          node.params.dir.size ∧
        tx = ⟨node.params.dir.address!
          (RClientsImplementation.leaderOf node (rt.ctx.curView ())),
          codec.enc (.relay proof), []⟩ := by
  unfold RClientsImplementation.admit_
  rcases hc : RClientsImplementation.candidate codec node rt.evt
    rt.ctx.incoming rt.ctx.readRequest expected rt.ctx.wellformed with
    _ | ⟨key, val, proof⟩
  · simp
  · dsimp only
    split
    · rename_i hl
      simp only [bne_iff_ne, ne_eq] at hl
      rw [ht, mem_nodeTransmit]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨key, val, proof, rfl, hl, h1, h2⟩
      · rintro (h | ⟨_, _, _, he, -, h1, h2⟩)
        · exact Or.inl h
        · cases he; exact Or.inr ⟨h1, h2⟩
    · rename_i hl
      simp only [bne_iff_ne, ne_eq, not_not] at hl
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, _, _, -, h1, -⟩)
        · exact h
        · exact absurd hl h1

def expOf {Env LazySig : Type} (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    RClientsAPI.ExpectedQ :=
  ExecutionLedger.expected (RClientsImplementation.stepLedger n
    rt.ctx.wellformed (rt.ctx.record ()) (rt.ctx.run ())).1

def node2Of {Env LazySig : Type} (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    RClientsImplementation.Node :=
  RClientsImplementation.unflightDecided
    (RClientsImplementation.release n
      (RClientsImplementation.stepLedger n rt.ctx.wellformed
        (rt.ctx.record ()) (rt.ctx.run ())).2.2)
    (rt.ctx.decided ())

def node4Of {Env LazySig : Type}
    (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    RClientsImplementation.Node :=
  RClientsImplementation.mark
    (admitOf (node2Of n rt) (RClientsImplementation.candidate codec
      (node2Of n rt) rt.evt rt.ctx.incoming rt.ctx.readRequest (expOf n rt)
      rt.ctx.wellformed))
    (rt.ctx.proposed ())

theorem node2Of_params {Env LazySig : Type} (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    (node2Of n rt).params = n.params := by
  unfold node2Of
  rw [unflightDecided_params, release_params]

theorem node4Of_params {Env LazySig : Type}
    (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    (node4Of codec n rt).params = n.params := by
  unfold node4Of
  rw [mark_params, admitOf_params, node2Of_params]

def StepSends (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Buffer RClientsAPI.Context LazySignature)
    (tx : EnumeratedNetwork.Transmission) : Prop :=
  (∃ key val proof,
      RClientsImplementation.candidate codec (node2Of n rt) rt.evt
        rt.ctx.incoming rt.ctx.readRequest (expOf n rt) rt.ctx.wellformed =
          some (key, val, proof) ∧
      RClientsImplementation.leaderOf n (rt.ctx.curView ()) ≠ n.params.id ∧
      RClientsImplementation.leaderOf n (rt.ctx.curView ()) <
        n.params.dir.size ∧
      tx = ⟨n.params.dir.address!
        (RClientsImplementation.leaderOf n (rt.ctx.curView ())),
        codec.enc (.relay proof), []⟩) ∨
  (∃ v, rt.ctx.entered () = some v ∧ ∃ key ∈ (node4Of codec n rt).arrivals,
      RelayTx codec (node4Of codec n rt) (expOf n rt) v key tx)

theorem leaderOf_params (m n : RClientsImplementation.Node)
    (h : m.params = n.params) (v : View) :
    RClientsImplementation.leaderOf m v = RClientsImplementation.leaderOf n v :=
  by simp only [RClientsImplementation.leaderOf, h]

theorem mem_handleStep (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Buffer RClientsAPI.Context LazySignature)
    (ht : rt.sys.transmit = EnumeratedNetwork.nodeTransmit n.params.dir)
    (tx : EnumeratedNetwork.Transmission) :
    tx ∈ (RClientsImplementation.handleStep codec n rt).2 ↔
      tx ∈ rt.env ∨ StepSends codec n rt tx := by
  have h2 := node2Of_params n rt
  have h4 := node4Of_params codec n rt
  have hadm := mem_admit codec (node2Of n rt) rt (by rw [h2, ht]) (expOf n rt)
    rt.env tx
  rw [leaderOf_params _ _ h2, h2] at hadm
  have hfst := admit_fst codec (node2Of n rt) rt (expOf n rt) rt.env
  have hrel : ∀ v buf, tx ∈ RClientsImplementation.relayHeld codec
      (node4Of codec n rt) rt.sys buf (expOf n rt) v 0 ↔ tx ∈ buf ∨
        ∃ key ∈ (node4Of codec n rt).arrivals,
          RelayTx codec (node4Of codec n rt) (expOf n rt) v key tx := by
    intro v buf
    rw [mem_relayHeld codec _ rt.sys (by rw [h4, ht])]
    constructor
    · rintro (h | ⟨j, -, hj, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, List.getElem_mem hj, h⟩
    · rintro (h | ⟨key, hk, h⟩)
      · exact Or.inl h
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hk
        exact Or.inr ⟨j, Nat.zero_le _, hj, h⟩
  have hstep : (RClientsImplementation.handleStep codec n rt).2 =
      match rt.ctx.entered () with
      | some v => RClientsImplementation.relayHeld codec (node4Of codec n rt)
          rt.sys (RClientsImplementation.admit_ codec (node2Of n rt) rt
            (expOf n rt) rt.env).2 (expOf n rt) v 0
      | none => (RClientsImplementation.admit_ codec (node2Of n rt) rt
          (expOf n rt) rt.env).2 := by
    unfold RClientsImplementation.handleStep node4Of
    dsimp only
    rw [← hfst]
    rfl
  rw [hstep]
  unfold StepSends
  rcases he : rt.ctx.entered () with _ | v
  · simp only [reduceCtorEq, false_and, exists_false, or_false]
    exact hadm
  · simp only [Option.some.injEq, exists_eq_left']
    rw [hrel, hadm, or_assoc]

theorem handleHelper_env (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Buffer RClientsAPI.Context LazySignature)
    (ht : rt.sys.transmit = EnumeratedNetwork.nodeTransmit n.params.dir) :
    RClientsImplementation.handleHelper codec n rt =
      ((RClientsImplementation.handleHelper codec n { rt with env := ∅ }).1,
        rt.env ∪ (RClientsImplementation.handleHelper codec n
          { rt with env := ∅ }).2) := by
  have hstep : RClientsImplementation.handleStep codec n rt =
      ((RClientsImplementation.handleStep codec n { rt with env := ∅ }).1,
        rt.env ∪ (RClientsImplementation.handleStep codec n
          { rt with env := ∅ }).2) := by
    apply Prod.ext
    · rw [handleStep_fst, handleStep_fst]
      rfl
    · ext tx
      rw [Finset.mem_union, mem_handleStep codec n rt ht,
        mem_handleStep codec n { rt with env := ∅ } ht]
      simp only [Finset.notMem_empty, false_or]
      rfl
  unfold RClientsImplementation.handleHelper
  rcases rt with ⟨sys, env, ctx, evt⟩
  cases evt with
  | timeout t => simp
  | interrupt => exact hstep
  | message msg sigs => exact hstep

theorem valid_buffer_empty {M : Type} (codec : Codec.Bytes M) :
    ProofBuilder.TransmissionEncodingValidBuffer codec ∅ := by
  intro tx htx; simp at htx

theorem handleHelper_valid (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Buffer RClientsAPI.Context LazySignature)
    (ht : rt.sys.transmit = EnumeratedNetwork.nodeTransmit n.params.dir)
    (henv : rt.env = ∅) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (RClientsImplementation.handleHelper codec n rt).2 := by
  have hrel : ∀ (proof : ViewProof) (a : Runtime.Address),
      ProofBuilder.ValidEncoding codec
        (({ dest := a, msg := codec.enc (.relay proof), sigs := [] } :
          EnumeratedNetwork.Transmission)).msg ∧
      ∀ i : Nat, ∀ h : i < ([] : List LazySignature).length,
        ProofBuilder.ValidEncoding codec ([] : List LazySignature)[i] :=
    fun proof a => ⟨⟨_, rfl⟩, fun i h => by simp at h⟩
  have hstep : ProofBuilder.TransmissionEncodingValidBuffer codec
      (RClientsImplementation.handleStep codec n rt).2 := by
    intro tx htx
    rcases (mem_handleStep codec n rt ht tx).1 htx with h0 | hs
    · rw [henv] at h0; simp at h0
    rcases hs with ⟨-, -, proof, -, -, -, rfl⟩ |
        ⟨v, -, key, -, -, -, -, -, rfl⟩
    · exact hrel _ _
    · exact hrel _ _
  unfold RClientsImplementation.handleHelper
  rcases rt with ⟨sys, env, ctx, evt⟩
  cases evt with
  | timeout t =>
    dsimp only
    rw [show env = ∅ from henv]
    exact valid_buffer_empty codec
  | interrupt => exact hstep
  | message msg sigs => exact hstep

theorem relayHeld_congr {Env LazySig : Type}
    (codec : Codec.Bytes RClientsImplementation.Message)
    (node : RClientsImplementation.Node)
    (sys sys' : NodeRuntime.Procedures Env LazySig)
    (h : sys.transmit = sys'.transmit) (expected : RClientsAPI.ExpectedQ)
    (view : View) (env : Env) (i : Nat) :
    RClientsImplementation.relayHeld codec node sys env expected view i =
      RClientsImplementation.relayHeld codec node sys' env expected view i := by
  induction hk : node.arrivals.length - i using Nat.strong_induction_on
    generalizing i env with
  | _ k ih =>
    rw [RClientsImplementation.relayHeld, RClientsImplementation.relayHeld]
    by_cases hi : i ≥ node.arrivals.length
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte, h]
      exact ih (node.arrivals.length - (i + 1)) (by omega) _ (i + 1) rfl

theorem handleHelper_congr {Env LazySig : Type}
    (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt rt' : NodeRuntime.Input Env RClientsAPI.Context LazySig)
    (ht : rt.sys.transmit = rt'.sys.transmit) (he : rt.env = rt'.env)
    (hc : rt.ctx = rt'.ctx) (hv : rt.evt = rt'.evt) :
    RClientsImplementation.handleHelper codec n rt =
      RClientsImplementation.handleHelper codec n rt' := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases rt' with ⟨sys', env', ctx', evt'⟩
  simp only at ht he hc hv
  subst he hc hv
  unfold RClientsImplementation.handleHelper RClientsImplementation.handleStep
    RClientsImplementation.admit_
  simp only [ht, relayHeld_congr codec _ sys sys' ht]

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RClientsImplementation.Message) :
    ProofBuilder.ProgramHandleValid program
      RClientsImplementation.interface crypto codec Eq Eq := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed time
  have ht : ∀ (input : Runtime.Input Buffer RClientsAPI.Context
      LazySignature), input.sys.transmit = EnumeratedNetwork.transmit →
      (input.atNodes node.params.dir).sys.transmit =
        EnumeratedNetwork.nodeTransmit node.params.dir := by
    intro input h
    show node.params.dir.transmitter input.sys.transmit = _
    rw [h, EnumeratedNetwork.transmitter_transmit]
  refine ⟨?_, ?_, ?_, nofun, rfl⟩
  · simp only [program_handle]
    rw [handleHelper_env codec node _ (ht _ rfl)]
    rfl
  · simp only [program_handle]
    exact handleHelper_valid codec node _ (ht _ rfl) rfl
  · simp only [program_handle]
    exact handleHelper_congr codec node _ _ rfl rfl rfl rfl

theorem inertUnderTimeout :
    JoinNetwork.InertUnderTimeout program := by
  intro codec params input hto
  rcases input with ⟨sys, env, ctx, evt⟩
  cases evt with
  | timeout t =>
    show RClientsImplementation.handleHelper codec
      (RClientsImplementation.init params)
      (Runtime.Input.atNodes (RClientsImplementation.init params).params.dir
        ⟨sys, env, ctx, .timeout t⟩) = _
    exact RClientsImplementation.handleHelper_timeout codec _ _ t rfl
  | _ => exact hto.elim

theorem emptyIsInit : JoinNetwork.EmptyIsInit program := by
  intro params node hE
  simp [program, ProofBuilder.networkProgram, RClientsImplementation.leaf,
    RClientsImplementation.empty] at hE

noncomputable abbrev nextOf {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (st : RClientsNetwork.State) (tr : RClientsNetwork.Transition Nonce) :
    RClientsNetwork.State :=
  EnumeratedNetwork.nextState crypto addr (program.handle codec) st tr

noncomputable def stepRt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : RClientsNetwork.State) (tr : RClientsNetwork.Transition Nonce)
    (dest : Nat) (ctx : RClientsAPI.Context) :
    NodeRuntime.Input Buffer RClientsAPI.Context LazySignature :=
  Runtime.Input.atNodes st.nodes[dest]!.get!.params.dir
    { sys := EnumeratedNetwork.procedures crypto
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
      env := ∅, ctx := ctx, evt := EnumeratedNetwork.transitionEvent crypto tr }

theorem nextState_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (st : RClientsNetwork.State) (tr : RClientsNetwork.Transition Nonce) :
    (nextOf crypto addr codec st tr).nodes = st.nodes ∨
    (∃ dest ctx l, tr = .local_ dest ctx l ∧ dest < st.nodes.length ∧
      st.nodes[dest]!.isSome = true ∧ EnumeratedNetwork.TransitionOk st tr ∧
      (nextOf crypto addr codec st tr).nodes =
        st.nodes.set dest
          (some (RClientsImplementation.handleHelper codec
            st.nodes[dest]!.get! (stepRt crypto st tr dest ctx)).1)) := by
  by_cases hok : EnumeratedNetwork.TransitionOk st tr
  · rcases tr with g | ⟨dest, ctx, l⟩
    · left
      cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]
    · right
      have hok' := hok
      simp only [EnumeratedNetwork.TransitionOk] at hok'
      refine ⟨dest, ctx, l, rfl, hok'.1, hok'.2.1, hok, ?_⟩
      simp only [nextOf, EnumeratedNetwork.nextState, hok, not_true_eq_false,
        dite_false, Option.get_eq_get!]
      rfl
  · left
    rcases tr with g | ⟨dest, ctx, l⟩
    · cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]
    · cases l <;> simp [nextOf, EnumeratedNetwork.nextState, hok]

theorem nextNode_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (st : RClientsNetwork.State) (tr : RClientsNetwork.Transition Nonce)
    (i : Nat) :
    (nextOf crypto addr codec st tr).nodes[i]! = st.nodes[i]! ∨
    (∃ ctx l, tr = .local_ i ctx l ∧ i < st.nodes.length ∧
      st.nodes[i]!.isSome = true ∧ EnumeratedNetwork.TransitionOk st tr ∧
      (nextOf crypto addr codec st tr).nodes[i]! =
        some (RClientsImplementation.handleHelper codec st.nodes[i]!.get!
          (stepRt crypto st tr i ctx)).1) := by
  rcases nextState_step crypto addr codec st tr with
    hn | ⟨dest, ctx, l, htr, hd, hs, hok, hn⟩
  · left; rw [hn]
  · rw [hn]
    by_cases hi : i = dest
    · subst hi
      right
      refine ⟨ctx, l, htr, hd, hs, hok, ?_⟩
      rw [getElem!_pos _ i (by simpa using hd)]
      simp
    · left
      simp [List.getElem?_set_ne (Ne.symm hi)]

theorem next_length {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (st : RClientsNetwork.State) (tr : RClientsNetwork.Transition Nonce) :
    (nextOf crypto addr codec st tr).nodes.length = st.nodes.length :=
  (NetworkSimplification.nextState_facts crypto addr _ st tr).2.2.1

theorem next_is_some {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (st : RClientsNetwork.State) (tr : RClientsNetwork.Transition Nonce)
    (i : Nat) :
    (nextOf crypto addr codec st tr).nodes[i]!.isSome =
      st.nodes[i]!.isSome := by
  rcases nextNode_at crypto addr codec st tr i with
    h | ⟨_, _, _, _, hs, _, h⟩ <;> rw [h]
  rw [hs]; rfl

theorem stepRt_ctx_evt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : RClientsNetwork.State) (tr : RClientsNetwork.Transition Nonce)
    (dest : Nat) (ctx : RClientsAPI.Context) :
    (stepRt crypto st tr dest ctx).ctx = ctx ∧
    (stepRt crypto st tr dest ctx).evt =
      EnumeratedNetwork.transitionEvent crypto tr :=
  ⟨rfl, rfl⟩

theorem next_honest_node {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (st : RClientsNetwork.State) (tr : RClientsNetwork.Transition Nonce)
    (i : Nat) (n' : RClientsImplementation.Node)
    (h : HonestNode (nextOf crypto addr codec st tr).nodes i n') :
    ∃ n, HonestNode st.nodes i n ∧
      (n' = n ∨ ∃ rt : NodeRuntime.Input Buffer RClientsAPI.Context
          LazySignature,
        n' = (RClientsImplementation.handleHelper codec n rt).1) := by
  have h' := honestNode_iff_getElem!.1 h
  rcases nextNode_at crypto addr codec st tr i with
    he | ⟨ctx, l, -, -, hs, -, he⟩
  · rw [he] at h'
    exact ⟨n', honestNode_iff_getElem!.2 h', Or.inl rfl⟩
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    rw [he, hn] at h'
    simp only [Option.get!_some, Option.some.injEq] at h'
    exact ⟨n, honestNode_iff_getElem!.2 hn, Or.inr ⟨_, h'.symm⟩⟩

noncomputable abbrev absState
    (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State) : AbstractRClients.State :=
  ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNodeAt
    st

noncomputable abbrev absTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State) (tr : RClientsNetwork.Transition Nonce) :
    AbstractRClients.Transition Nonce :=
  { base := NetworkAbstraction.filterTransition st tr,
    abs := interpretTransition crypto addr codec cparams st tr }

theorem absState_nodes
    (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State) :
    (absState codec cparams st).nodes =
      st.nodes.map (Option.map interpretNode) := by
  apply List.ext_getElem
  · simp [ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes,
      Dafny.Seq.getElem_gen, List.getElem_map, Fin.getElem_fin,
      interpretNodeAt]
    split <;> simp_all

theorem absState_getElem!
    (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State) (i : Nat) :
    (absState codec cparams st).nodes[i]! =
      st.nodes[i]!.map interpretNode := by
  rw [absState_nodes]
  by_cases h : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa using h), getElem!_pos _ i h]
    simp
  · rw [getElem!_neg _ i (by simpa using h), getElem!_neg _ i h]
    rfl

theorem absState_honest
    (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State) (i : Nat) (node : AbstractRClients.Node) :
    HonestNode (absState codec cparams st).nodes i node ↔
      ∃ n, HonestNode st.nodes i n ∧ interpretNode n = node := by
  rw [absState_nodes]
  exact honestNode_map

theorem absState_length
    (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State) :
    (absState codec cparams st).nodes.length = st.nodes.length := by
  rw [absState_nodes]; simp

theorem next_extra {Nonce : Type}
    (tickOk : AbstractRClients.State → Prop)
    (nextNode : AbstractRClients.State → AbstractRClients.Transition Nonce →
      NodeID → AbstractRClients.Node → AbstractRClients.Node)
    (ast : AbstractRClients.State)
    (atr : AbstractRClients.Transition Nonce) :
    (ProofBuilder.next tickOk (fun st _ => st.extra) nextNode ast atr).extra =
      ast.extra := by
  rcases atr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · unfold ProofBuilder.next
    split_ifs <;> cases g <;> rfl
  · unfold ProofBuilder.next
    simp

theorem next_nodes {Nonce : Type} (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce)
    (tickOk : AbstractRClients.State → Prop)
    (nextExtra : AbstractRClients.State → AbstractRClients.Transition Nonce →
      AbstractRClients.ExtraState)
    (ast : AbstractRClients.State)
    (atr : AbstractRClients.Transition Nonce) :
    (ProofBuilder.next tickOk nextExtra
      (AbstractRClients.nextNode pcall crypto) ast atr).nodes =
      ProofBuilder.nextNodes (AbstractRClients.nextNode pcall crypto) ast
        atr := by
  rcases atr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · have : ProofBuilder.nextNodes (AbstractRClients.nextNode pcall crypto)
        ast ⟨.global g, abs⟩ = ast.nodes := by
      apply List.ext_getElem
      · simp [ProofBuilder.nextNodes]
      · intro i h1 h2
        simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen,
          Fin.getElem_fin, AbstractRClients.nextNode]
        split <;> simp_all
    rw [this]
    unfold ProofBuilder.next
    split_ifs <;> cases g <;> rfl
  · unfold ProofBuilder.next
    simp

theorem nextNodes_getElem! {Nonce : Type}
    (f : AbstractRClients.State → AbstractRClients.Transition Nonce → NodeID →
      AbstractRClients.Node → AbstractRClients.Node)
    (ast : AbstractRClients.State)
    (atr : AbstractRClients.Transition Nonce) (i : Nat) :
    (ProofBuilder.nextNodes f ast atr)[i]! =
      ast.nodes[i]!.map (f ast atr i) := by
  by_cases h : i < ast.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using h),
      getElem!_pos _ i h]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nextNodes] using h),
      getElem!_neg _ i h]
    rfl

theorem list_ext_getElem! {α : Type} {l l' : List (Option α)}
    (hl : l.length = l'.length) (h : ∀ i, i < l.length → l[i]! = l'[i]!) :
    l = l' := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  rwa [getElem!_pos l i h1, getElem!_pos l' i h2] at this

theorem filterTransition_local {Nonce : Type} (st : RClientsNetwork.State)
    (dest : Nat) (ctx : RClientsAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    NetworkAbstraction.filterTransition st
      (.local_ dest ctx l : RClientsNetwork.Transition Nonce) =
        .local_ dest ctx l := by
  simp [NetworkAbstraction.filterTransition]

theorem filterTransition_global {Nonce : Type} (st : RClientsNetwork.State)
    (g : EnumeratedNetwork.GlobalTransition) :
    ∃ g', NetworkAbstraction.filterTransition st
      (.global g : RClientsNetwork.Transition Nonce) = .global g' := by
  unfold NetworkAbstraction.filterTransition
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

def BaseInvar (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State) : Prop :=
  ∀ id n, HonestNode st.nodes id n →
    n.params.toPublicParameters = interpretParams cparams ∧
    n.params.size = st.nodes.length ∧ n.params.id = id

theorem init_nodes (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State)
    (hinit : EnumeratedNetwork.Init
      (RClientsImplementation.program (Env := Buffer)
        (LazySig := LazySignature)).init cparams st) :
    st.nodes.length = cparams.length ∧
    ∀ id n, HonestNode st.nodes id n → ∃ p,
      HonestNode cparams id p ∧ n = RClientsImplementation.init p := by
  obtain ⟨-, hn⟩ := hinit
  refine ⟨by rw [hn]; simp [EnumeratedNetwork.initNodes], ?_⟩
  intro id n h
  have h' : cparams[id]?.map (Option.map RClientsImplementation.init) =
      some (some n) := by
    rw [← EnumeratedNetwork.initNodes_get]
    have : st.nodes[id]? = some (some n) := h
    rw [hn] at this
    exact this
  obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.1 h'
  rcases x with _ | p
  · simp at hxe
  · simp only [Option.map_some, Option.some.injEq] at hxe
    exact ⟨p, hx, hxe.symm⟩

theorem baseInvar_init (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State)
    (hag : ProofBuilder.Params.Agree
      (fun p : RClientsAPI.Parameters => p.toPublicParameters) cparams)
    (hI : RClientsImplementation.implParamsOk cparams)
    (hinit : EnumeratedNetwork.Init
      (RClientsImplementation.program (Env := Buffer)
        (LazySig := LazySignature)).init cparams st) :
    BaseInvar cparams st := by
  obtain ⟨hlen, hnode⟩ := init_nodes cparams st hinit
  intro id n h
  obtain ⟨p, hp, rfl⟩ := hnode id n h
  obtain ⟨hsz, hid⟩ := hI.1 id p hp
  exact ⟨interpretParams_eq cparams hag id p hp, by rw [hlen]; exact hsz,
    hid⟩

theorem baseInvar_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State) (tr : RClientsNetwork.Transition Nonce)
    (hinv : BaseInvar cparams st) :
    BaseInvar cparams (nextOf crypto addr codec st tr) := by
  intro id n' h
  obtain ⟨n, hn, hn'⟩ := next_honest_node crypto addr codec st tr id n' h
  have hp : n'.params = n.params := by
    rcases hn' with rfl | ⟨rt, rfl⟩
    · rfl
    · exact handleHelper_params ..
  rw [hp, next_length]
  exact hinv id n hn

theorem handle_interpret {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State) (dest : Nat) (ctx : RClientsAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : RClientsImplementation.Node) (hn : st.nodes[dest]! = some n)
    (hinv : BaseInvar cparams st) :
    interpretNode (RClientsImplementation.handleHelper codec n
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).1 =
      AbstractRClients.nextNodeLocal (privateCall codec) crypto
        (absState codec cparams st)
        (absTransition crypto addr codec cparams st (.local_ dest ctx l))
        (interpretNode n) := by
  obtain ⟨hpub, -, -⟩ := hinv dest n (honestNode_iff_getElem!.2 hn)
  obtain ⟨hc, he⟩ := stepRt_ctx_evt crypto st
    (.local_ dest ctx l : RClientsNetwork.Transition Nonce) dest ctx
  refine handleHelper_interpret crypto codec _ _ n _ dest l ?_ ?_ hpub.symm
  · rw [hc]; exact filterTransition_local st dest ctx l
  · rw [he]
    show _ = EnumeratedNetwork.transitionEvent crypto
      (NetworkAbstraction.filterTransition st _)
    rw [filterTransition_local]

theorem nextOf_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (st : RClientsNetwork.State) (dest : Nat) (ctx : RClientsAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : RClientsNetwork.Transition Nonce)) :
    (nextOf crypto addr codec st (.local_ dest ctx l)).nodes =
        st.nodes.set dest
          (some (RClientsImplementation.handleHelper codec
            st.nodes[dest]!.get!
              (stepRt crypto st (.local_ dest ctx l) dest ctx)).1) := by
  simp only [nextOf, EnumeratedNetwork.nextState, hok, not_true_eq_false,
    dite_false, Option.get_eq_get!]
  rfl

theorem nextOf_not_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (st : RClientsNetwork.State) (tr : RClientsNetwork.Transition Nonce)
    (hok : ¬ EnumeratedNetwork.TransitionOk st tr) :
    (nextOf crypto addr codec st tr).nodes = st.nodes := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]
  · cases l <;> simp [nextOf, EnumeratedNetwork.nextState, hok]

theorem nextOf_global {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (st : RClientsNetwork.State) (g : EnumeratedNetwork.GlobalTransition) :
    (nextOf crypto addr codec st
      (.global g : RClientsNetwork.Transition Nonce)).nodes = st.nodes := by
  by_cases hok : EnumeratedNetwork.TransitionOk st
      (.global g : RClientsNetwork.Transition Nonce)
  · cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]
  · cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]

theorem nodes_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State) (tr : RClientsNetwork.Transition Nonce)
    (hinv : BaseInvar cparams st) :
    (absState codec cparams (nextOf crypto addr codec st tr)).nodes =
      ProofBuilder.nextNodes
        (AbstractRClients.nextNode (privateCall codec) crypto)
        (absState codec cparams st)
        (absTransition crypto addr codec cparams st tr) := by
  apply list_ext_getElem!
  · rw [absState_nodes, ProofBuilder.nextNodes, Dafny.Seq.length_gen,
      absState_nodes]
    simp [next_length]
  · intro i _
    rw [absState_getElem!, nextNodes_getElem!, absState_getElem!,
      Option.map_map]
    rcases tr with g | ⟨dest, ctx, l⟩
    · obtain ⟨g', hg⟩ := filterTransition_global (Nonce := Nonce) st g
      rw [nextOf_global crypto addr codec st g]
      cases st.nodes[i]! with
      | none => rfl
      | some n =>
        simp only [Option.map_some, Function.comp_apply,
          AbstractRClients.nextNode, absTransition, hg]
    · by_cases hok : EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx l : RClientsNetwork.Transition Nonce)
      · rw [nextOf_ok crypto addr codec st dest ctx l hok,
          List.getElem!_set_option]
        by_cases hi : dest = i ∧ i < st.nodes.length
        · obtain ⟨rfl, hl⟩ := hi
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hok.2.1
          simp only [hl, and_self, ↓reduceIte, hn, Option.get!_some,
            Option.map_some, Function.comp_apply, AbstractRClients.nextNode,
            absTransition, filterTransition_local]
          rw [handle_interpret crypto addr codec cparams st dest ctx l n hn
            hinv]
          simp only [absTransition, filterTransition_local]
        · simp only [hi, ↓reduceIte]
          cases st.nodes[i]! with
          | none => rfl
          | some n =>
            have hne : i ≠ dest := by
              intro h; subst h
              exact hi ⟨rfl, by have := hok.1; omega⟩
            simp [AbstractRClients.nextNode, absTransition,
              filterTransition_local, hne]
      · rw [nextOf_not_ok crypto addr codec st _ hok]
        rcases hn : st.nodes[i]! with _ | n
        · rfl
        · simp only [Option.map_some, Function.comp_apply,
            AbstractRClients.nextNode, absTransition, filterTransition_local]
          by_cases hi : i = dest
          · subst hi
            have hlt : i < st.nodes.length := by
              by_contra h
              rw [getElem!_neg _ i h] at hn; cases hn
            cases l with
            | timeout t =>
              simp [AbstractRClients.nextNodeLocal]
            | _ => exact absurd ⟨hlt, by rw [hn]; rfl, trivial⟩ hok
          · simp [hi]

theorem interpretNode_init (p : RClientsAPI.Parameters) :
    interpretNode (RClientsImplementation.init p) =
      AbstractRClients.initNode := by
  simp only [interpretNode, RClientsImplementation.init, Erased.out_mk,
    AbstractRClients.initNode]

theorem init_interpret
    (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State)
    (hinit : EnumeratedNetwork.Init
      (RClientsImplementation.program (Env := Buffer)
        (LazySig := LazySignature)).init cparams st) :
    AbstractRClients.Init (absState codec cparams st) := by
  intro id node h
  obtain ⟨n, hn, rfl⟩ := (absState_honest codec cparams st id node).1 h
  obtain ⟨p, -, rfl⟩ := (init_nodes cparams st hinit).2 id n hn
  exact interpretNode_init p

theorem publicAt_interpret
    (cparams : List (Option RClientsAPI.Parameters))
    (hag : ProofBuilder.Params.Agree
      (fun p : RClientsAPI.Parameters => p.toPublicParameters) cparams) :
    ProofBuilder.Params.PublicAt
      (fun p : RClientsAPI.Parameters => p.toPublicParameters)
      (interpretParams cparams) cparams :=
  fun i p hp => interpretParams_eq cparams hag i p hp

theorem queryOk (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State) (hinv : BaseInvar cparams st)
    (id : NodeID) (evt : Event)
    (n : RClientsImplementation.Node) (hn : st.nodes[id]! = some n)
    (input : ProgramQuery.Input LazySignature)
    (hsafe : AbstractRClients.AllocCnt n.params.toPublicParameters
        (interpretNode n) ∧ AbstractRClients.HeldAbove (interpretNode n)) :
    AbstractRClients.QueryValid (privateCall codec) codec
      (absState codec cparams st) id
      (RClientsImplementation.interface codec n input) := by
  have hh : HonestNode st.nodes id n := honestNode_iff_getElem!.2 hn
  obtain ⟨hpub, hsz, hid⟩ := hinv id n hh
  unfold AbstractRClients.QueryValid
  rw [ifHonest_of_honestNode ((absState_honest codec cparams st id _).2
    ⟨n, hh, rfl⟩)]
  have hl : (absState codec cparams st).nodes.length = st.nodes.length :=
    absState_length codec cparams st
  have hpar : (absState codec cparams st).extra.params =
      n.params.toPublicParameters := hpub.symm
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ :=
    interface_reads (absState codec cparams st) id n
      (input.atNodes n.params.dir) hpar (by rw [hl]; exact hsz) hid
  refine ⟨⟨q1, q2, q3, q4, q5, q6, q7, ?_, hsafe.2⟩, fun _ => rfl⟩
  rw [hpar]
  exact hsafe.1

def Invar (P : RClientsImplementation.Node → Prop)
    (_codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (st : RClientsNetwork.State) : Prop :=
  BaseInvar cparams st ∧ ∀ id n, HonestNode st.nodes id n → P n

def measureOf {Nonce Prefix : Type} (_crypto : Cryptosystem Nonce)
    (_codec : Codec.Bytes RClientsImplementation.Message)
    (_cparams : List (Option RClientsAPI.Parameters))
    (t : AbstractRClients.Task) (_st : RClientsNetwork.State) :
    Prefix × EnumeratedNetwork.Task :=
  t.elim

noncomputable def refinementOf {Nonce Prefix : Type}
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (P : RClientsImplementation.Node → Prop) (pfx0 : Prefix)
    (less : Order.T Prefix) :
    AbstractRClients.Route RClientsAPI.Parameters
      RClientsImplementation.Node RClientsImplementation.Message Nonce
      Prefix :=
  { pfx0 := pfx0,
    Less := less,
    refst := interpretExtra,
    refn := interpretNodeAt,
    reftr := fun _ => interpretTransition crypto addr,
    measure := measureOf,
    Invar := Invar P }

theorem reachableOf {Nonce Prefix : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (P : RClientsImplementation.Node → Prop) (pfx0 : Prefix)
    (less : Order.T Prefix)
    (hag : ProofBuilder.Params.Agree
      (fun p : RClientsAPI.Parameters => p.toPublicParameters) cparams)
    (hI : RClientsImplementation.implParamsOk cparams)
    (hwf : Order.WellFounded less)
    (hP0 : ∀ p, P (RClientsImplementation.init p))
    (hPstep : ∀ n (rt : NodeRuntime.Input Buffer RClientsAPI.Context
        LazySignature), P n →
      P (RClientsImplementation.handleHelper codec n rt).1)
    (hPsafe : ∀ n, P n →
      AbstractRClients.AllocCnt n.params.toPublicParameters
        (interpretNode n) ∧ AbstractRClients.HeldAbove (interpretNode n)) :
    AbstractRClients.Reachable privateCall crypto addr codec cparams
      (refinementOf crypto addr P pfx0 less) program
      RClientsImplementation.interface := by
  have hinit : ∀ st, EnumeratedNetwork.Init program.init cparams st →
      Invar P codec cparams st := by
    intro st h
    refine ⟨baseInvar_init cparams st hag hI h, ?_⟩
    intro id n hn
    obtain ⟨p, -, rfl⟩ := (init_nodes cparams st h).2 id n hn
    exact hP0 p
  have hnext : ∀ st tr, Invar P codec cparams st →
      Invar P codec cparams (nextOf crypto addr codec st tr) := by
    intro st tr ⟨hb, hp⟩
    refine ⟨baseInvar_next crypto addr codec cparams st tr hb, ?_⟩
    intro id n' h
    obtain ⟨n, hn, hn'⟩ := next_honest_node crypto addr codec st tr id n' h
    rcases hn' with rfl | ⟨rt, rfl⟩
    · exact hp id _ hn
    · exact hPstep _ rt (hp id _ hn)
  refine ⟨hwf, ProofBuilder.relation_eq,
    ProofBuilder.queryValidCompatible_eq _, programHandleValid crypto codec,
    ?_, ?_, ?_, ?_, fun t => t.elim⟩
  ·
    intro st
    exact ⟨fun _ => trivial, fun h =>
      ⟨hinit st h, publicAt_interpret cparams hag,
        init_interpret codec cparams st h⟩⟩
  ·
    intro st id evt h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h.2.2
    have hg : st.nodes[id]!.get h.2.2 = n := by simp [hn]
    rw [hg]
    have hi := hinit st h.1
    exact queryOk codec cparams st hi.1 id evt n hn _
      (hPsafe n (hi.2 id n (honestNode_iff_getElem!.2 hn)))
  ·
    rintro st tr ⟨hinv, -⟩
    refine ⟨hnext st tr hinv, ?_, ?_⟩
    · show interpretExtra codec cparams (nextOf crypto addr codec st tr) =
        (ProofBuilder.next (fun _ => True) (fun st _ => st.extra)
          (AbstractRClients.nextNode (privateCall codec) crypto)
          (absState codec cparams st)
          (absTransition crypto addr codec cparams st tr)).extra
      rw [next_extra]
      rfl
    · refine Eq.trans ?_ (next_nodes (privateCall codec) crypto _ _ _ _).symm
      exact nodes_next crypto addr codec cparams st tr hinv.1
  ·
    intro st tr id evt h _
    have hs' := next_is_some crypto addr codec st tr id
    rw [h.2.2.1] at hs'
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
    have hn'' : (EnumeratedNetwork.nextState crypto addr (program.handle codec)
        st tr).nodes[id]! = some n' := hn'
    rw [hn'']
    have hi := hnext st tr h.1
    exact queryOk codec cparams _ hi.1 id evt n' hn' _
      (hPsafe n' (hi.2 id n' (honestNode_iff_getElem!.2 hn')))

end RClientsRemoveNetwork
