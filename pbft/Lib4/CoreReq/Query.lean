import Lib4.CoreReq.Invariant
import Framework.Link.ParamsProof

open Runtime (NodeID Event Time)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

theorem queryInput_at (d : Runtime.Directory.Indexed)
    (input : ProgramQuery.Input LazySignature) :
    (ProgramQuery.Input.atNodes d input).evt = input.evt := rfl

theorem queryOk {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (id : NodeID) (evt : Event)
    (input : NodeRuntime.QueryInput LazySignature)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : input.evt = evt) (h7 : Invar crypto addr codec cparams st) :
    AbstractCoreReq.QueryValid (privateCall crypto codec) codec
      (aState codec cparams st) id evt
      (CoreReqImplementation.interfaceHelper codec st.nodes[id]!.get!
        input) := by
  have hA := a_nodeAt codec cparams st id
  have hdA : id < (aState codec cparams st).nodes.length ∧
      (aState codec cparams st).nodes[id]!.isSome = true :=
    ⟨by rw [hA.1]; exact h1.1, by rw [hA.2.1 h1.1]; exact h1.2⟩
  have hinv := h7.nodes id h1
  rw [AbstractCoreReq.queryValid_eq, dite_eq_left_of_eq_true (eq_true hdA)]
  have hg : (aState codec cparams st).nodes[id]!.get hdA.2 =
      interpretNodeHelper codec st.nodes[id]!.get! := by
    rw [Option.get_eq_get!, hA.2.2 h1]
  rw [hg]
  have hlen : (aState codec cparams st).nodes.length = st.nodes.length := hA.1
  have hpar : (aState codec cparams st).extra.params =
      interpretParams st.nodes := rfl
  subst h5
  refine
    ⟨⟨rfl, rfl, rfl, rfl, rfl, fun e => ?_, fun s => ?_, rfl, fun e => ?_,
    fun k => ?_, ?_, fun e wf oc => ?_, hinv.nodeId,
    by simp only [CoreReqImplementation.interfaceHelper,
        CoreReqImplementation.holding, interpretNodeHelper]
       exact decide_eq_decide.2 (KeyMap.size_pos_iff_toMap _),
    ?_, rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [
      CoreReqImplementation.interfaceHelper,
      CoreReqImplementation.leads, hlen, hpar, hinv.size, hinv.nodeId,
      hinv.leader0]
    rw [Bool.eq_iff_iff]; simp
  · simp [
      CoreReqImplementation.interfaceHelper,
      CoreReqImplementation.woken, CoreReqImplementation.wokenAt,
      AbstractCoreReq.WokenAt, interpretNodeHelper]
  · exact proposables_eq codec _ e 0
  · simp only [CoreReqImplementation.interfaceHelper, CoreReqImplementation.holds,
      interpretNodeHelper]
    exact Bool.eq_iff_iff.2
      ⟨fun h => decide_eq_true ((KeyMap.mem_toMap _ _).2
          ((KeyMap.mem_iff_contains _ _).2 h)),
        fun h => (KeyMap.mem_iff_contains _ _).1
          ((KeyMap.mem_toMap _ _).1 (of_decide_eq_true h))⟩
  · simp only [CoreReqImplementation.interfaceHelper, CoreReqImplementation.relayed]
    cases input.evt <;> rfl
  · exact admitting_eq codec _ _ _ e wf oc hinv.issuers
      ⟨hinv.capacity.symm, hinv.allotment.symm⟩
  · show CoreReqImplementation.initLike _ = _
    have hi := initLike_iff codec st.nodes[id]!.get!
    cases hb : CoreReqImplementation.initLike st.nodes[id]!.get!
    · rw [hb] at hi
      exact (decide_eq_false (fun h => Bool.false_ne_true (hi.2 h))).symm
    · rw [hb] at hi
      exact (decide_eq_true (hi.1 rfl)).symm

theorem mc_honestNodes_at (nodes : List (Option CoreReqImplementation.Node))
    (i : Nat) (h : i < (EnumeratedNetwork.honestNodes nodes).length) :
    (EnumeratedNetwork.honestNodes nodes)[i] = nodes[i]!.isSome := by
  have hi : i < nodes.length := by rw [EnumeratedNetwork.honestNodes_spec nodes]; exact h
  simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
  rw [List.getElem!_eq_getElem _ _ hi]

def ParamInitC (params0 params1 : CoreAPI.Parameters) : Prop :=
  params0.toPublicParameters = params1.toPublicParameters

def ParamsFull (params : List (Option CoreAPI.Parameters)) : Prop :=
  ProofBuilder.Params.ParamsOkFull
    CoreAPI.Parameters.size CoreAPI.Parameters.id
      ParamInitC params

theorem ParamsFull.of_agree {params : List (Option CoreAPI.Parameters)}
    (h : ProofBuilder.Params.Agree
      (fun p : CoreAPI.Parameters => p.toPublicParameters) params)
    (hI : CoreImplementation.implParamsOk params) :
      ParamsFull params := by
  obtain ⟨pub, hpub⟩ := h
  obtain ⟨hid, hq⟩ := hI
  obtain ⟨i0, p0, h0⟩ := hq.exists
  refine ProofBuilder.Params.ParamsOkFull.of_old
      ⟨⟨i0, h0.lt, h0.isSome, ?_⟩, hq⟩
  rw [honestNode_iff_getElem!.1 h0, Option.get!_some]
  intro i p hp
  exact ⟨(hpub i p hp).trans (hpub i0 p0 h0).symm, (hid i p hp).1,
      (hid i p hp).2⟩

theorem mc_find_ok (nodes : List (Option CoreReqImplementation.Node))
    (id0 : Nat) (h1 : id0 < nodes.length ∧ nodes[id0]!.isSome = true) :
    SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length ∧
      nodes[SeqUtil.find (EnumeratedNetwork.honestNodes nodes)]!.isSome = true := by
  have hlen := EnumeratedNetwork.honestNodes_spec nodes
  have hf := SeqUtil.find_spec (EnumeratedNetwork.honestNodes nodes)
  have hlt : SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length := by
    by_contra hc
    have hle : id0 < SeqUtil.find (EnumeratedNetwork.honestNodes nodes) := by omega
    have := SeqUtil.find_at (EnumeratedNetwork.honestNodes nodes) id0 hle
    rw [mc_honestNodes_at] at this
    rw [h1.2] at this; cases this
  have hs1 := hf.2 (by omega)
  rw [mc_honestNodes_at] at hs1
  exact ⟨hlt, hs1⟩

theorem mc_interpretParams_is
    (nodes : List (Option CoreReqImplementation.Node)) (id0 : Nat)
    (pp : CoreAPI.Parameters)
    (h1 : id0 < nodes.length ∧ nodes[id0]!.isSome = true)
    (h2 : ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
      ParamInitC nodes[id]!.get!.params pp) : interpretParams nodes =
      (⟨pp.duration, pp.capacity, pp.allotment, pp.vduration,
        pp.leader0, pp.period,
        pp.window, pp.issuers⟩ : AbstractCoreReq.Parameters) := by
  have ht := mc_find_ok nodes id0 h1
  simp only [interpretParams]
  simp only [ht.1, ht.2, and_self, ↓reduceIte]
  exact h2 _ ht

theorem mc_initNodes_get (cparams : List (Option CoreAPI.Parameters))
    (i : Nat) : (EnumeratedNetwork.initNodes CoreReqImplementation.init cparams)[i]! =
      Option.map CoreReqImplementation.init cparams[i]! := by
  by_cases hi : i < cparams.length
  · rw [getElem!_pos _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_pos _ i hi]
    simp only [EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_neg _ i hi]
    rfl

theorem mc_init_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir
      (crypto.directory addr) cparams)
    (h2 : EnumeratedNetwork.Init CoreReqImplementation.init cparams st) :
    Invar crypto addr codec cparams st ∧
    ProofBuilder.PublicInit (S := AbstractCoreReq.sig
          (Codec.Bytes Message → AbstractCoreReq.PrivateCall) Message) cparams
      AbstractCoreReq.Init (aState codec cparams st) := by
  obtain ⟨⟨_, _, hpm, hdon⟩, hnodes⟩ := h2
  have hpm' : st.sched.pendingm = ∅ := Finset.card_eq_zero.mp hpm
  have hdon' : ∀ k, k ∉ st.sched.donet := by
    intro k hk
    rw [Dafny.Map.size_eq_card_keys, Finset.card_eq_zero] at hdon
    have : k ∈ st.sched.donet.keys := by simpa using hk
    rw [hdon] at this; simp at this
  have hget : ∀ i :
      Nat, st.nodes[i]! = Option.map CoreReqImplementation.init
      cparams[i]! := by intro i; rw [hnodes, mc_initNodes_get]
  have hlen : st.nodes.length =
      cparams.length := by rw [hnodes]; simp [EnumeratedNetwork.initNodes]
  obtain ⟨⟨i0, hi0, hi0s, hpi⟩, -⟩ := ProofBuilder.Params.ParamsOkFull.old h1
  have hnode : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      ∃ p, cparams[i]! = some p ∧
        st.nodes[i]!.get! = CoreReqImplementation.init p ∧
        p.size = st.nodes.length ∧ p.id = i ∧
        ParamInitC p cparams[i0]!.get! := by
    intro i ⟨hi, hs⟩
    rw [hget] at hs ⊢
    cases hp : cparams[i]! with
    | none => rw [hp] at hs; cases hs
    | some p =>
      obtain ⟨a, c, d⟩ := hpi.get i ⟨by omega, by rw [hp]; rfl⟩
      simp only [hp, Option.get!_some] at a c d
      exact ⟨p, rfl, rfl, by rw [hlen]; exact c, d, a⟩
  have hs0 : st.nodes[i0]!.isSome = true := by
    rw [hget]; cases hc : cparams[i0]! with
    | none => rw [hc] at hi0s; cases hi0s
    | some p => rfl
  have hip :=
    mc_interpretParams_is st.nodes i0 cparams[i0]!.get! ⟨by omega, hs0⟩
    (fun id hid => by
      obtain ⟨p, _, hn, _, _, a⟩ := hnode id hid
      rw [hn]; exact a)
  have hcl : clocksOf st = Dafny.Map.empty := by
    apply Dafny.Map.ext; intro k
    simp only [clocksOf, Dafny.Map.get?_filter]
    split
    · rw [(Dafny.Map.get?_eq_none_iff _ _).2 (hdon' k)]; rfl
    · rfl
  have hDinit : NodesAtDir crypto addr st := EnumeratedNetwork.NodesAtDirectory.init
      (dirOf := fun n : CoreReqImplementation.Node => n.params.dir) hD
      (fun i p hp => by
        have c := (hpi.get i ⟨hp.lt, hp.isSome⟩).2.1
        rw [honestNode_iff_getElem!.1 hp, Option.get!_some] at c
        exact c)
      (fun _ => rfl) st hnodes
  refine ⟨⟨fun id hid => ?_, ⟨fun k hk => absurd hk (hdon' k),
    fun e he => ?_⟩, hDinit, ⟨fun e ⟨he, _⟩ => ?_, fun e he => ?_⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, _, hn, a, b, c⟩ := hnode id hid
    rw [hn]
    have c1 := congrArg CoreAPI.PublicParameters.duration c
    have c2 := congrArg CoreAPI.PublicParameters.capacity c
    have c3 := congrArg CoreAPI.PublicParameters.allotment c
    have c4 := congrArg CoreAPI.PublicParameters.vduration c
    have c5 := congrArg CoreAPI.PublicParameters.leader0 c
    have c6 := congrArg CoreAPI.PublicParameters.period c
    have c7 := congrArg CoreAPI.PublicParameters.window c
    have c8 := congrArg CoreAPI.PublicParameters.issuers c
    exact
      { size := a, nodeId := b,
        duration := by rw [hip]; exact c1
        capacity := by rw [hip]; exact c2
        allotment := by rw [hip]; exact c3
        vduration := by rw [hip]; exact c4
        leader0 := by rw [hip]; exact c5
        time := Nat.zero_le _
        replica := fun k hk => by
          simp [CoreReqImplementation.init] at hk
        period := by rw [hip]; exact c6
        window := by rw [hip]; exact c7
        issuers := by rw [hip]; exact c8
        asleep := fun _ => rfl }
  · rw [hpm'] at he; simp at he
  · rw [hpm'] at he; simp at he
  · rw [hpm'] at he; simp at he
  · intro i p hp
    have hp1 := (hpi.get i ⟨hp.lt, hp.isSome⟩).1
    rw [honestNode_iff_getElem!.1 hp, Option.get!_some] at hp1
    show p.toPublicParameters = interpretParams st.nodes
    rw [hip]
    exact hp1
  · refine (AbstractCoreReq.initNodes_iff _).2 ?_
    intro i ⟨hi, hs⟩
    rw [(a_nodeAt codec cparams st 0).1] at hi
    rw [(a_nodeAt codec cparams st i).2.1 hi] at hs
    rw [Option.get_eq_get!, (a_nodeAt codec cparams st i).2.2 ⟨hi, hs⟩]
    obtain ⟨p, _, hn, _⟩ := hnode i ⟨hi, hs⟩
    rw [hn]
    exact (interp_init codec _).1 rfl
  · exact hcl
  · funext k
    show learnOf codec st k = none
    simp [learnOf, Dafny.IMap.ofPred, learnCreated, hpm']

theorem query_init {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (id : NodeID) (evt : Event)
    (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir
      (crypto.directory addr) cparams) (h2 : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsStateNodeAt crypto codec cparams
      interpretExtra interpretNode CoreReqImplementation.program
        (AbstractCoreReq.QueryValid (privateCall crypto codec) codec)
      CoreReqImplementation.interface st id evt := by
  intro ⟨hinit, hid, hs⟩
  have hinv := (mc_init_ok crypto (addr := addr) codec cparams st h1 hD hinit).1
  have hg : st.nodes[id]!.get hs = st.nodes[id]!.get! := Option.get_eq_get! _
  simp only
  rw [hg, CoreReqImplementation.interface]
  exact queryOk crypto (addr := addr) codec cparams st id evt _ ⟨hid, hs⟩
    (queryInput_at _ _) hinv

theorem query_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (id : NodeID) (evt : Event) (h : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTransitionNodeAt crypto addr codec
      cparams interpretExtra interpretNode (fun _ => interpretTransition crypto addr) (Invar crypto addr)
        CoreReqImplementation.program
      (AbstractCoreReq.QueryValid (privateCall crypto codec) codec)
        CoreReqImplementation.interface (fun _ _ => True) st tr id evt :=
      by
  intro ⟨hinv, hid, hs, _⟩ _
  obtain ⟨hinv', hlen, hsome, _, _, _⟩ :=
      invar_next crypto (addr := addr) codec cparams st tr hinv
  have hs' : (nextSt crypto addr codec st tr).nodes[id]!.isSome = true := by
    rw [hsome id hid]; exact hs
  have hid' : id < (nextSt crypto addr codec st tr).nodes.length := by
    rw [hlen]; exact hid
  have heq : (nextSt crypto addr codec st tr).nodes[id]! =
      some (nextSt crypto addr codec st tr).nodes[id]!.get! := by
    revert hs'; cases (nextSt crypto addr codec st tr).nodes[id]! <;> simp
  have heq' : (EnumeratedNetwork.nextState crypto
      addr ((CoreReqImplementation.program (Env := Buffer)
        (LazySig := LazySignature)).handle codec) st tr).nodes[id]! =
      some (nextSt crypto addr codec st tr).nodes[id]!.get! := heq
  rw [heq']
  dsimp only
  rw [CoreReqImplementation.interface]
  exact queryOk crypto (addr := addr) codec cparams (nextSt crypto addr codec st tr) id
    evt _ ⟨hid', hs'⟩ (queryInput_at _ _) hinv'

theorem mc_deadline_ok {K : Type} (P : K → Prop) [DecidablePred P]
    (C : K → Finset Nat) (delay time : Nat) (k : K)
    (hk : Dafny.IMap.Mem (Dafny.IMap.ofPred P (fun k => deadlineOf (C k) delay))
        k) (hP : P k → (C k).card > 0 ∧ ∀ x, x ∈ C k → time ≤ x + delay) :
    time ≤
      Dafny.IMap.get (Dafny.IMap.ofPred P (fun k => deadlineOf (C k) delay)) k
      hk := by
  have hp : P k := by
    unfold Dafny.IMap.Mem Dafny.IMap.ofPred at hk
    by_contra h; simp [h] at hk
  obtain ⟨hc, hx⟩ := hP hp
  have hg :
      Dafny.IMap.get (Dafny.IMap.ofPred P (fun k => deadlineOf (C k) delay)) k
      hk = deadlineOf (C k) delay := by
    simp [Dafny.IMap.get, Dafny.IMap.ofPred, hp]
  rw [hg]
  obtain ⟨x, hxm⟩ := Finset.card_pos.1 hc
  exact hx _ (Set_.min_le_and_mem _ x hxm).2

theorem learnCreated_in (codec : Codec.Bytes Message)
    (pm : Finset EnumeratedNetwork.MessageEvent) (d : NodeID) (e : Nat)
    (c : ViewProof) (x : Nat) :
    x ∈ learnCreated codec pm d e c ↔
      ∃ ev, ev ∈ pm ∧ ev.dest = d ∧
        AbstractCoreReq.epochCertOf codec ev.msg = some (e, c) ∧
        ev.created = x := by
  simp [learnCreated, and_assoc]

theorem state_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (h : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir
      (crypto.directory addr) cparams) :
    ProofBuilder.ReducedConditionsStateAt codec cparams
      interpretExtra interpretNode
      (Invar crypto addr) CoreReqImplementation.program
        AbstractCoreReq.TickOk
      (ProofBuilder.PublicInit (S := AbstractCoreReq.sig
          (Codec.Bytes Message → AbstractCoreReq.PrivateCall) Message) cparams
        AbstractCoreReq.Init) st := by
  refine ⟨fun ⟨_, htick⟩ hst => ?_, fun hinit => mc_init_ok crypto (addr := addr) codec
      cparams st h hD hinit⟩
  have hstab : st.sched.stable = true := hst
  obtain ⟨hmd, htd⟩ := htick
  refine ⟨(AbstractCoreReq.clocksOk_iff _).2 fun id hid => ?_, fun k hk => ?_⟩
  · have hA := a_nodeAt codec cparams st id
    have hidA : id < (aState codec cparams st).nodes.length ∧
        (aState codec cparams st).nodes[id]!.isSome = true := hid
    have hid1 : id < st.nodes.length := by rw [← hA.1]; exact hidA.1
    have hid2 :
        st.nodes[id]!.isSome = true := by rw [← hA.2.1 hid1]; exact hidA.2
    obtain ⟨hd1, hd2⟩ := htd id ⟨hstab, hid1⟩
    have hH : HonestAt st.nodes id := ⟨hid1, hid2⟩
    have hm : id ∈ clocksOf st := by
      simp only [clocksOf, Dafny.Map.mem_filter, decide_eq_true_eq]
      exact ⟨hd1, hH⟩
    refine ⟨hm, ?_⟩
    have hgv : (clocksOf st).get id hm = st.sched.donet.get! id := by
      rw [Dafny.Map.get_eq_get!]
      simp only [Dafny.Map.get!, clocksOf, Dafny.Map.get?_filter,
          decide_eq_true_eq]
      simp only [hH, ↓reduceIte]
    show st.sched.time ≤ (clocksOf st).get id hm + st.sched.delay
    rw [hgv]; exact hd2
  · refine mc_deadline_ok _ (fun k : NodeID × Nat × ViewProof =>
      learnCreated codec st.sched.pendingm k.1 k.2.1 k.2.2) _ _ k hk
      (fun hp => ⟨hp.2, fun x hx => ?_⟩)
    obtain ⟨e, he, hed, -, hec⟩ := (learnCreated_in codec _ _ _ _ _).1 hx
    rw [← hec]
    exact hmd e ⟨he, by rw [hed]; exact hp.1.1⟩

end CoreReqRemoveNetwork
