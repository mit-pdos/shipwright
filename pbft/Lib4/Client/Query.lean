import Lib4.Client.Extra

open Runtime (NodeID Event Signature Signer)
open NodeRuntime (Verifier)
open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace ClientRemoveNetwork

theorem honestNodes_is_some_at {Node : Type}
    (nodes : List (Option Node)) (i : Nat) :
    (EnumeratedNetwork.honestNodes nodes)[i]! = (nodes[i]!).isSome := by
  rw [ProofBuilder.network_honestNodes_eq_map]
  by_cases h : i < nodes.length
  · rw [getElem!_pos _ i (by simpa using h), getElem!_pos _ i h]; simp
  · rw [getElem!_neg _ i (by simpa using h), getElem!_neg _ i h]; rfl

theorem verify_honest_signed {Nonce : Type} (crypto : Cryptosystem Nonce)
    {Node : Type} (nodes : List (Option Node))
    (signed : Finset EnumeratedNetwork.Envelope)
    (src : NodeID) (m : Runtime.Message) (s : Signature)
    (h1 : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes nodes) signed
        src m s () = true)
    (h2 : src < nodes.length) (h3 : nodes[src]!.isSome = true) :
    ({ src := src, msg := m } : EnumeratedNetwork.Envelope) ∈ signed := by
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at h1
  apply h1.2
  refine ⟨by simpa [← EnumeratedNetwork.honestNodes_spec] using h2, ?_⟩
  rw [honestNodes_is_some_at]; exact h3

theorem interpretSend_of_verify' {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (hinv : Invar crypto addr codec cparams st) (m : Runtime.Message) (s : Signature)
    (val : ProtocolDefinitions.Value)
    (h1 : (interpretParams st.nodes).client < st.nodes.length)
    (h2 : st.nodes[(interpretParams st.nodes).client]!.isSome = true)
    (hv : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      (interpretParams st.nodes).client m s () = true)
    (hd : codec.dec m = some (.request val)) :
    interpretSend st.nodes = some val := by
  have hs := verify_honest_signed crypto st.nodes st.sched.signed _ m s hv h1 h2
  obtain ⟨-, -, -, -, -, hcl⟩ := hinv
  obtain ⟨-, hcve, -⟩ := hcl ⟨h1, h2⟩
  have := hcve { src := (interpretParams st.nodes).client, msg := m } ⟨hs, rfl⟩
  simp only [hd] at this
  obtain ⟨-, -, -, h⟩ := this
  simp only [interpretSend, h1, h2, and_self, ↓reduceIte]
  exact h

theorem checkReceivedMessageOk_of_invar {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (hinv : Invar crypto addr codec cparams st)
    (id : NodeID) (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome = true)
    (sign : Signer LazySignature) (verify : Verifier)
    (hv : verify = EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed) (evt : Event) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let pcall := privateCall crypto codec
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign, verify := verify, hash := crypto.hash },
        evt := evt }
    AbstractClient.CheckReceivedMessageOk pcall
      (AbstractClient.proxy pcall crypto ast)
      (ClientImplementation.interfaceHelper codec st.nodes[id]!.get!
          input).checkReceivedMessage := by
  intro ast pcall input proof
  subst hv
  have hni := hinv.2.1 id ⟨h1, h2⟩
  have hcl : st.nodes[id]!.get!.params.client =
      (interpretParams st.nodes).client := hni.1
  have hlt : (interpretParams st.nodes).client <
      (EnumeratedNetwork.honestNodes st.nodes).length := by
    rw [← hcl, ← hni.named.2.1]; exact hni.named.2.2.2
  have heq : (ClientImplementation.interfaceHelper codec st.nodes[id]!.get!
      input).checkReceivedMessage
      proof () = pcall.unseal_ ast.extra.priv proof := by
    simp only [ClientImplementation.interfaceHelper,
      ClientImplementation.checkReceivedMessage,
        ClientImplementation.doCheckReceivedMessage,
      pcall, privateCall, unseal_, ast, ProofBuilder.interpretStateExtra,
        interpretExtra,
      input, hcl, EnumeratedNetwork.nodeVerify_of_lt crypto _ _ hlt]
    rcases RuntimeLibrary.unpackPair proof with _ | ⟨m, s⟩
    · rfl
    · simp only
      rcases codec.dec m with _ | ((val) | _ | _) <;> try rfl
  refine ⟨heq, ?_⟩
  intro hsome hok
  rw [heq] at hsome
  simp only [pcall, privateCall, unseal_, ast, ProofBuilder.interpretStateExtra,
    interpretExtra] at hsome ⊢
  simp only [AbstractClient.proxy_old, ast, ProofBuilder.interpretStateExtra,
    interpretExtra,
    interpretNodes_length_eq, interpretNodes_map_helper, Bool.and_eq_true,
      decide_eq_true_eq,
    Option.isSome_map] at hok ⊢
  revert hsome
  rcases RuntimeLibrary.unpackPair proof with _ | ⟨m, s⟩
  · simp
  · simp only
    rcases hd : codec.dec m with _ | ((val) | _ | _) <;> simp only [Option.isSome_none,
      Bool.false_eq_true, IsEmpty.forall_iff]
    split
    next hv =>
      intro _
      rw [interpretSend_of_verify' crypto (addr := addr) codec cparams st hinv m s val
          hok.1 hok.2 hv hd]
      simp
    · simp

theorem sendable_is_request {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node) (client : NodeID)
    (id : NodeID) (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome = true)
    (sign : Signer LazySignature) (evt : Event) :
    let priv : Private :=
      { client := client, nodes := st.nodes, signed := st.sched.signed }
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.nodeVerify crypto
                   (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed, hash := crypto.hash },
        evt := evt }
    (ClientImplementation.interfaceHelper codec st.nodes[id]!.get!
      input).nowSendableMessage () =
      match evt with
      | .message msg sigs => validateRequest crypto codec priv id msg sigs
      | _ => none := by
  intro priv input
  rcases evt with _ | _ | ⟨msg, sigs⟩
  · rfl
  · rfl
  · simp only [validateRequest, CheckRequest, priv, h1, h2, true_and]
    simp only [ClientImplementation.interfaceHelper,
      ClientImplementation.checkSendableMessage,
        ClientImplementation.checkSendableMessageHelper,
      input]
    split
    · rcases hd : codec.dec msg with _ | ((val) | _ | _) <;>
        simp [RuntimeLibrary.futureNone,
                                          ClientImplementation.doCheckSendableMessage]
    · simp [RuntimeLibrary.futureNone]

theorem nowSendOk_of_invar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (hinv : Invar crypto addr codec cparams st)
    (id : NodeID) (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome = true)
    (sign : Signer LazySignature) (verify : Verifier)
    (hv : verify = EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed) (evt : Event) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let pcall := privateCall crypto codec
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign, verify := verify, hash := crypto.hash },
        evt := evt }
    AbstractClient.NowSendOk pcall crypto codec
      (AbstractClient.proxy pcall crypto ast) id evt
      (interpretNodeHelper codec st.nodes[id]!.get!)
      ((ClientImplementation.interfaceHelper codec st.nodes[id]!.get!
          input).nowSendableMessage ()) := by
  intro ast pcall input
  subst hv
  have hni := hinv.2.1 id ⟨h1, h2⟩
  have hcl : st.nodes[id]!.get!.params.client =
      (interpretParams st.nodes).client := hni.1
  rw [sendable_is_request crypto codec st (interpretParams st.nodes).client id
      h1 h2 sign evt]
  obtain ⟨node, hnode⟩ := Option.isSome_iff_exists.mp h2
  rw [hnode, Option.get!_some] at hcl ⊢
  rcases evt with _ | _ | ⟨msg, sigs⟩
  · simp [AbstractClient.NowSendOk, AbstractClient.RequestReceiveOk]
  · simp [AbstractClient.NowSendOk, AbstractClient.RequestReceiveOk]
  · simp only [AbstractClient.NowSendOk, AbstractClient.RequestReceiveOk]
    have hpriv : (AbstractClient.proxy pcall crypto ast).extra.priv =
        { client := (interpretParams st.nodes).client, nodes := st.nodes,
          signed := st.sched.signed } := rfl
    have hreq : pcall.request = validateRequest crypto codec := rfl
    have hun : pcall.unseal_ = unseal_ crypto codec := rfl
    rw [hpriv, hreq, hun]
    by_cases hc : CheckRequest crypto codec
      { client := (interpretParams st.nodes).client, nodes := st.nodes,
        signed := st.sched.signed } id msg sigs
    · have hc' := hc
      obtain ⟨-, -, hck⟩ := hc'
      simp only [hnode, Option.get!_some,
        ClientImplementation.checkSendableMessage,
        ClientImplementation.checkSendableMessageHelper] at hck
      split at hck
      next hrs =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrs
        rcases hd :
            codec.dec msg with _ | ((val) | _ | _) <;> simp only [hd] at hck
        all_goals try simp [RuntimeLibrary.futureNone] at hck
        simp only [ClientImplementation.doCheckSendableMessage, hcl] at hck
        split at hck
        next hver =>
          replace hver :=
            ((EnumeratedNetwork.nodeVerify_eq_true_iff _ _ _ _ _ _).1 hver).2
          have hreqv : validateRequest crypto codec
              { client := (interpretParams st.nodes).client, nodes := st.nodes,
                signed := st.sched.signed } id msg sigs =
              some (val, RuntimeLibrary.packPair msg sigs[0]!) := by
            simp only [validateRequest, hc, ↓reduceIte, hd]
          have hun' : unseal_ crypto codec
              { client := (interpretParams st.nodes).client, nodes := st.nodes,
                signed :=
                  st.sched.signed } (RuntimeLibrary.packPair msg sigs[0]!) =
                  some val := by
            simp only [unseal_, SpecLibrary.unpack_pack, hd]
            simp [hver]
          rw [hreqv]
          simp only [Option.isSome_some, Option.get!_some, hun',
              true_and, and_true]
          refine ⟨?_, fun _ => trivial⟩
          simp only [true_iff]
          refine ⟨by simp [interpretNodeHelper, hrs.1], ?_⟩
          intro hok
          simp only [AbstractClient.proxy_old, ast,
            ProofBuilder.interpretStateExtra,
            interpretExtra, interpretNodes_length_eq, interpretNodes_map_helper,
              Bool.and_eq_true,
            decide_eq_true_eq, Option.isSome_map] at hok ⊢
          rw [interpretSend_of_verify' crypto (addr := addr) codec cparams st hinv msg _
            val hok.1 hok.2 hver hd]
          simp
        · simp at hck
      · simp [RuntimeLibrary.futureNone] at hck
    · have : validateRequest crypto codec
          { client := (interpretParams st.nodes).client, nodes := st.nodes,
            signed := st.sched.signed } id msg sigs = none := by
        simp [validateRequest, hc]
      simp [this]

theorem interpreted_node_is_helper
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node) (id : Nat)
    (h2 : st.nodes[id]!.isSome = true) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st)[id]!.isSome =
      true ∧
    (ProofBuilder.interpretNodes interpretNode codec cparams st)[id]!.get! =
      interpretNodeHelper codec st.nodes[id]!.get! := by
  rw [interpretNodes_map_helper]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2
  simp [hn]

theorem queryValid_of_invar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node) (hc : Codec.Invertible codec)
    (hinv : Invar crypto addr codec cparams st)
    (id : NodeID) (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome = true)
    (sign : Signer LazySignature) (verify : Verifier)
    (hv : verify = EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed) (evt : Event) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let input : NodeRuntime.QueryInput LazySignature :=
      { sys := { sign := sign, verify := verify, hash := crypto.hash },
        evt := evt }
    AbstractClient.QueryValid ((privateCall crypto) codec) crypto
      codec ast id evt
      (ClientImplementation.interfaceHelper codec st.nodes[id]!.get!
        input) := by
  intro ast input
  obtain ⟨ha1, ha2⟩ := interpreted_node_is_helper codec cparams st id h2
  have hl : id < ast.nodes.length := by
    simp [ast, ProofBuilder.interpretStateExtra, interpretNodes_length_eq, h1]
  rw [AbstractClient.queryValid_old]
  split
  swap
  · rename_i hn; exact absurd ⟨hl, ha1⟩ hn
  simp only [ast, ProofBuilder.interpretStateExtra] at ha2 ⊢
  rw [ha2]
  exact ⟨nowSendOk_of_invar crypto (addr := addr) codec cparams st hinv id h1 h2
    sign verify hv evt,
    nowTerminateOk_of_invar crypto (addr := addr) codec cparams st hc hinv id h1 h2
      sign verify hv evt,
    checkReceivedMessageOk_of_invar crypto (addr := addr) codec cparams st hinv id h1 h2
      sign verify hv evt,
    rfl⟩

theorem init_state_nodes_are
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (h : EnumeratedNetwork.Init ClientImplementation.init cparams st) :
    st.nodes.length = cparams.length ∧
    ∀ i : Nat, st.nodes[i]! = (cparams[i]!).map ClientImplementation.init := by
  have hn := h.2
  have hl : st.nodes.length = cparams.length := by
    rw [hn]; simp [EnumeratedNetwork.initNodes]
  refine ⟨hl, fun i => ?_⟩
  by_cases hi : i < cparams.length
  · rw [getElem!_pos _ i (by omega), getElem!_pos _ i hi]
    simp only [hn, EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by omega), getElem!_neg _ i hi]
    rfl

def ParamsFull (params : List (Option ClientImplementation.ImplParameters)) :
    Prop :=
  ProofBuilder.Params.ParamsOkFull ClientAPI.Parameters.size
    ClientAPI.Parameters.id
    (ProofBuilder.Params.ParamInit ClientAPI.Parameters.toPublicParameters
      ClientAPI.Parameters.priv) params

abbrev ParamsInitC (params : List (Option ClientImplementation.ImplParameters))
    (pp : ClientImplementation.ImplParameters) : Prop :=
  ProofBuilder.Params.ParamsInitFull ClientAPI.Parameters.size
    ClientAPI.Parameters.id
    (ProofBuilder.Params.ParamInit ClientAPI.Parameters.toPublicParameters
      ClientAPI.Parameters.priv) params pp

theorem ParamsFull.of_agree
    {params : List (Option ClientImplementation.ImplParameters)}
    (h : ProofBuilder.Params.Agree
      (fun p : ClientImplementation.ImplParameters => p.toPublicParameters)
        params)
    (hI : ClientImplementation.implParamsOk params) : ParamsFull params :=
  ProofBuilder.Params.ParamsOkFull.of_parts
    (ProofBuilder.Params.exists_paramInit hI.2.1.exists h hI.2.2) hI.1 hI.2.1

theorem honestParams_spec
    (params : List (Option ClientImplementation.ImplParameters)) :
    (EnumeratedNetwork.honestNodes params).length = params.length :=
  (EnumeratedNetwork.honestNodes_spec params).symm

theorem init_interpretParams
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (h : EnumeratedNetwork.Init ClientImplementation.init cparams st)
    (hp : ParamsFull cparams) :
    ∃ pp : ClientImplementation.ImplParameters, ParamsInitC cparams pp ∧
      interpretParams st.nodes =
        { client := pp.client, duration := pp.duration } := by
  obtain ⟨⟨id0, hid0, hs0, hpi⟩, -⟩ := ProofBuilder.Params.ParamsOkFull.old hp
  obtain ⟨hl, hn⟩ := init_state_nodes_are cparams st h
  refine ⟨cparams[id0]!.get!, hpi, ?_⟩
  set honest := EnumeratedNetwork.honestNodes st.nodes with hhon
  have hhl : honest.length = st.nodes.length :=
      (EnumeratedNetwork.honestNodes_spec _).symm
  have hh0 : honest[id0]! = true := by
    rw [hhon, honestNodes_is_some_at, hn, Option.isSome_map]; exact hs0
  have hfind : SeqUtil.find honest < st.nodes.length := by
    by_contra hc
    have := SeqUtil.find_at honest id0 (by omega)
    rw [getElem!_pos _ id0 (by omega)] at hh0
    rw [this] at hh0
    exact absurd hh0 (by simp)
  have hfs := (SeqUtil.find_spec honest).2 (by omega)
  have hsome : st.nodes[SeqUtil.find honest]!.isSome = true := by
    rw [← honestNodes_is_some_at, ← hhon, getElem!_pos _ _ (by omega)]
    exact hfs
  simp only [interpretParams, ← hhon, hfind, hsome, and_self, ↓reduceIte]
  have hcs : cparams[SeqUtil.find honest]!.isSome = true := by
    rw [hn] at hsome; simpa using hsome
  obtain ⟨⟨hpub, -⟩, -, -⟩ :=
      hpi.get (SeqUtil.find honest) ⟨by rw [← hl]; exact hfind, hcs⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hcs
  rw [hn, hp]
  rw [hp] at hpub
  simp only [Option.map_some, Option.get!_some, ClientImplementation.init]
      at hpub ⊢
  exact hpub

theorem init_seqHonest
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (h : EnumeratedNetwork.Init ClientImplementation.init cparams st) :
    AbstractClient.seqHonest st.nodes = EnumeratedNetwork.honestNodes cparams := by
  obtain ⟨hl, hn⟩ := init_state_nodes_are cparams st h
  apply List.ext_getElem
  · simp [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes,
        EnumeratedNetwork.honestNodes, hl]
  · intro i h1 h2
    simp only [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes,
      EnumeratedNetwork.honestNodes, List.getElem_map]
    have := hn i
    rw [getElem!_pos _ i
      (by simpa [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes] using h1),
      getElem!_pos _ i (by simpa [EnumeratedNetwork.honestNodes,
        EnumeratedNetwork.honestNodes] using h2)] at this
    rw [this, Option.isSome_map]

theorem init_invar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (h : EnumeratedNetwork.Init ClientImplementation.init cparams st)
    (hp : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt ClientAPI.Parameters.dir
      (crypto.directory addr) cparams) (hN : ClientImplementation.NamedNodes cparams) :
    Invar crypto addr codec cparams st := by
  obtain ⟨hl, hn⟩ := init_state_nodes_are cparams st h
  obtain ⟨pp, hpi, hip⟩ := init_interpretParams cparams st h hp
  have h0 := h
  obtain ⟨⟨-, hsc, hpc, hdc⟩, -⟩ := h
  have hsigned : st.sched.signed = ∅ := Finset.card_eq_zero.mp hsc
  have hpend : st.sched.pendingm = ∅ := Finset.card_eq_zero.mp hpc
  have hdon : ∀ k, k ∉ st.sched.donet := by
    intro k hk
    have : k ∈ st.sched.donet.keys := (Dafny.Map.mem_keys _ _).mpr hk
    have hk0 : st.sched.donet.keys = ∅ := Finset.card_eq_zero.mp hdc
    rw [hk0] at this
    simp at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [init_seqHonest cparams st h0, hl, ← honestParams_spec]
    exact hp.2
  · rintro id ⟨hid, hs⟩
    have hcs : cparams[id]!.isSome = true := by rw [hn] at hs; simpa using hs
    obtain ⟨p, hpp⟩ := Option.isSome_iff_exists.mp hcs
    obtain ⟨⟨hpub, -⟩, hc3, hc4⟩ := hpi.get id ⟨by rw [← hl]; exact hid, hcs⟩
    have hc1 := congrArg ClientAPI.PublicParameters.client hpub
    have hc2 := congrArg ClientAPI.PublicParameters.duration hpub
    rw [hpp, Option.get!_some] at hc1 hc2 hc3 hc4
    have hhp := honestNode_iff_getElem!.2 hpp
    have hnn := hN id p hhp
    have hnd : st.nodes[id]!.get! = ClientImplementation.init p := by
      rw [hn, hpp]; rfl
    rw [hnd]
    simp only [NodeInvar, hip, ClientImplementation.init]
    refine ⟨hc1, hc2, by rw [hc3, hl], hc4, ?_, le_refl _, ?_, Nat.zero_le _,
                          fun _ => trivial,
      fun _ => trivial, fun hm => absurd hm (hdon _), ?_, ?_, ?_, hD id p hhp,
      hnn.1, hnn.2⟩
    · intro _ data hm; simp [Dafny.Map.empty] at hm
    · intro hm; simp at hm
    · intro hm; simp at hm
    · intro src hm; simp [Dafny.Map.empty] at hm
    · intro data hm; simp [Dafny.Map.empty] at hm
  · intro env henv
    rw [hsigned] at henv
    simp at henv
  · intro mevt hm
    rw [hpend] at hm
    simp at hm
  · intro _
    rw [hpend]; rfl
  · intro hcl
    have hcs : cparams[(interpretParams st.nodes).client]!.isSome = true := by
      have := hcl.2; rw [hn] at this; simpa using this
    obtain ⟨p, hpp⟩ := Option.isSome_iff_exists.mp hcs
    have hnd : st.nodes[(interpretParams st.nodes).client]!.get! =
        ClientImplementation.init p := by rw [hn, hpp]; rfl
    simp only [hnd, ClientImplementation.init]
    refine ⟨fun hm => by simp at hm, ?_, ?_⟩
    · intro env henv
      rw [hsigned] at henv
      simp at henv
    · intro mevt hm
      rw [hpend] at hm
      simp at hm

theorem interface_of_named {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Runtime.Time)
    (node : ClientImplementation.Node) (hp : NodeNamed crypto addr honest node)
    (sign : Signer LazySignature) (evt : Event) :
    ClientImplementation.interface codec node
      ({ sys := { sign := sign,
                  verify := (EnumeratedNetwork.procedures crypto honest signed
                    time).verify,
                  hash := (EnumeratedNetwork.procedures crypto honest signed
                    time).hash },
         evt := evt } : ProgramQuery.Input LazySignature) =
    ClientImplementation.interfaceHelper codec node
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.nodeVerify crypto honest signed, hash := crypto.hash },
        evt := evt } := by
  simp only [ClientImplementation.interface, ProgramQuery.Input.atNodes,
    ProgramQuery.Cryptography.atNodes, EnumeratedNetwork.procedures]
  rw [EnumeratedNetwork.verifier_verifyKey crypto honest signed _ hp.1.symm hp.2.1]

theorem reachable_query_init {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node) (id : NodeID)
    (evt : Event) (h1 : Codec.Invertible codec) (h2 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt ClientAPI.Parameters.dir
      (crypto.directory addr) cparams) (hN : ClientImplementation.NamedNodes cparams) :
    ProofBuilder.ReducedConditionsStateNodeAt crypto codec cparams
      interpretExtra interpretNode ClientImplementation.program
        (AbstractClient.QueryValid (privateCall crypto codec) crypto codec)
      ClientImplementation.interface st id evt := by
  intro h
  have hinv := init_invar crypto (addr := addr) codec cparams st h.1 h2 hD hN
  have hq := queryValid_of_invar crypto (addr := addr) codec cparams st h1 hinv id h.2.1 h.2.2
    (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      (if id ∈ st.sched.donet then st.sched.donet.get! id else 0)).sign
    (EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed)
      rfl evt
  have hg : st.nodes[id]!.get h.2.2 = st.nodes[id]!.get! := by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h.2.2
    simp [hn]
  simp only
  rw [hg, interface_of_named crypto (addr := addr) codec _ _ _ _
    (hinv.2.1 id ⟨h.2.1, h.2.2⟩).named]
  exact hq

theorem nextState_keeps_honest {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes ∧
    st'.nodes.length = st.nodes.length ∧
    ∀ i : Nat, st'.nodes[i]!.isSome = st.nodes[i]!.isSome := by
  intro st'
  have hm := ProofBuilder.nextState_map_isSome crypto
    addr (ClientImplementation.program.handle codec) st tr
  have hl : st'.nodes.length = st.nodes.length := by
    simpa using congrArg List.length hm
  refine ⟨by rw [ProofBuilder.network_honestNodes_eq_map,
    ProofBuilder.network_honestNodes_eq_map]; exact hm, hl, ?_⟩
  intro i
  rw [← honestNodes_is_some_at, ← honestNodes_is_some_at,
      ProofBuilder.network_honestNodes_eq_map,
    ProofBuilder.network_honestNodes_eq_map]
  exact congrArg (fun l => l[i]!) hm

theorem reachable_query_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (id : NodeID)
    (evt : Event) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) (h3 : id < st.nodes.length)
    (h4 : st.nodes[id]!.isSome = true) :
    ProofBuilder.ReducedConditionsTransitionNodeAt crypto addr codec
      cparams interpretExtra interpretNode (fun _ => interpretTransition crypto addr) (Invar crypto addr)
        ClientImplementation.program
      (AbstractClient.QueryValid (privateCall crypto codec) crypto codec)
        ClientImplementation.interface (fun _ _ => True) st tr id evt := by
  intro _ _
  have hinv' := reachable_invar crypto (addr := addr) codec cparams st tr h1 h2
  obtain ⟨hh, hl, hs⟩ := nextState_keeps_honest crypto (addr := addr) codec st tr
  set st' :=
    EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    with hst'
  have h3' : id < st'.nodes.length := by rw [hl]; exact h3
  have h4' : st'.nodes[id]!.isSome = true := by rw [hs]; exact h4
  have hq := queryValid_of_invar crypto (addr := addr) codec cparams st' h1 hinv' id h3' h4'
    (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      (if id ∈ st.sched.donet then st.sched.donet.get! id else 0)).sign
    (EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes) st'.sched.signed)
    (by rw [hh]) evt
  have hnm := (hinv'.2.1 id ⟨h3', h4'⟩).named
  rw [hh] at hnm
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp h4'
  rw [hn'] at hq hnm ⊢
  rw [Option.get!_some] at hnm
  dsimp only
  rw [interface_of_named crypto (addr := addr) codec _ _ _ _ hnm]
  exact hq

theorem init_state_node_is_init
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (h : EnumeratedNetwork.Init ClientImplementation.init cparams st) (i : Nat)
    (hs : st.nodes[i]!.isSome = true) :
    ∃ p, cparams[i]! = some p ∧
      st.nodes[i]! = some (ClientImplementation.init p) := by
  have hn := (init_state_nodes_are cparams st h).2 i
  rw [hn] at hs ⊢
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
      (by simpa using hs : cparams[i]!.isSome = true)
  exact ⟨p, hp, by rw [hp]; rfl⟩

theorem init_abstract (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (h : EnumeratedNetwork.Init ClientImplementation.init cparams st)
    (hp : ParamsFull cparams) : ProofBuilder.Params.PublicAt
      (fun p : ClientImplementation.ImplParameters => p.toPublicParameters)
      (interpretParams st.nodes) cparams ∧ AbstractClient.Init
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st) := by
  obtain ⟨pp, hpi, hip⟩ := init_interpretParams cparams st h hp
  have hsend : interpretSend st.nodes = none := by
    simp only [interpretSend]
    split
    next hc =>
      obtain ⟨p, -, hnd⟩ := init_state_node_is_init cparams st h _ hc.2
      rw [hnd]; rfl
    · rfl
  simp only [AbstractClient.Init, AbstractClient.initNodes_iff,
    honestNode_iff_guard, ProofBuilder.interpretStateExtra, interpretExtra]
  refine ⟨?_, ?_, by rw [hsend]; rfl, ?_, ?_, ?_, ?_⟩
  · intro i p hp
    obtain ⟨⟨hpub, -⟩, -, -⟩ := hpi.get i ⟨hp.lt, hp.isSome⟩
    rw [honestNode_iff_getElem!.1 hp, Option.get!_some] at hpub
    rw [hip]
    exact hpub
  · rintro i ⟨-, hs⟩
    have hs' : st.nodes[i]!.isSome = true := by
      rw [interpretNodes_map_helper, Option.isSome_map] at hs; exact hs
    obtain ⟨p, -, hnd⟩ := init_state_node_is_init cparams st h i hs'
    rw [interpretNodes_map_helper, hnd]
    simp [interpretNodeHelper, ClientImplementation.init]
  · simp only [interpretReceive]
    split
    next hc =>
      obtain ⟨p, -, hnd⟩ := init_state_node_is_init cparams st h _ hc.2
      rw [hnd]; rfl
    · rfl
  · simp only [interpretDeadline, hsend]
    split_ifs <;> simp_all
  · simp only [interpretTimer, interpretNodes_length_eq,
        interpretNodes_map_helper, Option.isSome_map]
    by_cases hc : (interpretParams st.nodes).client < st.nodes.length ∧
        st.nodes[(interpretParams st.nodes).client]!.isSome = true
    · simp only [hc, and_self, ↓reduceIte, Option.isSome_some]
    · simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
  · simp only [interpretTimer]
    split
    next hc =>
      obtain ⟨p, -, hnd⟩ := init_state_node_is_init cparams st h _ hc.2
      rw [hnd]; simp [ClientImplementation.init]
    · simp

theorem reachable_state {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node) (h1 : Codec.Invertible codec)
    (h2 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt ClientAPI.Parameters.dir
      (crypto.directory addr) cparams) (hN : ClientImplementation.NamedNodes cparams) :
    ProofBuilder.ReducedConditionsStateAt codec cparams
      interpretExtra interpretNode
      (Invar crypto addr) ClientImplementation.program AbstractClient.TickOk
      (ProofBuilder.PublicInit (S := AbstractClient.sig
        (PrivParams := ClientImplementation.PrivateParameters)
        (Codec.Bytes ClientImplementation.Message → AbstractClient.PrivateCall
          Private) Private ClientImplementation.Message) cparams
        (AbstractClient.Init (Private := Private))) st := by
  refine ⟨?_, fun h =>
      ⟨init_invar crypto (addr := addr) codec cparams st h h2 hD hN,
      init_abstract codec cparams st h h2⟩⟩
  rintro ⟨hinv, htick⟩
  have hclient : ∀ v, interpretSend st.nodes = some v →
      (interpretParams st.nodes).client < st.nodes.length ∧
      st.nodes[(interpretParams st.nodes).client]!.isSome = true ∧
      st.nodes[(interpretParams st.nodes).client]!.get!.sendreqval =
        some v := by
    intro v hv
    simp only [interpretSend] at hv
    split at hv
    · rename_i hc; exact ⟨hc.1, hc.2, hv⟩
    · simp at hv
  simp only [AbstractClient.TickOk, ProofBuilder.interpretStateExtra,
      interpretExtra]
  constructor
  ·
    intro hsd
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsd
    rw [hd, Option.get!_some]
    have hdl : st.sched.stable = true ∧
        ¬ AbstractClient.AllSendsDelivered
          (ProofBuilder.interpretNodes interpretNode codec cparams st) ∧
        (interpretSend st.nodes).isSome = true ∧
        AllRequestsLive codec st.nodes st.sched.pendingm ∧
        d = Set_.max_
          (clientPendingRequestBounds codec st.nodes st.sched.pendingm) +
          st.sched.delay + 1 := by
      unfold interpretDeadline at hd
      split_ifs at hd <;> simp_all
    obtain ⟨-, hasd, hss, hall, rfl⟩ := hdl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hss
    obtain ⟨hc1, hc2, hc3⟩ := hclient v hv
    simp only [AbstractClient.allSendsDelivered_iff, not_forall] at hasd
    obtain ⟨id, ⟨hid1, hid2⟩, hid3⟩ := hasd
    simp only [Decidable.not_not] at hid3
    rw [interpretNodes_length_eq] at hid1
    rw [interpretNodes_map_helper, Option.isSome_map] at hid2
    rw [interpretNodes_map_helper] at hid3
    obtain ⟨node, hnode⟩ := Option.isSome_iff_exists.mp hid2
    rw [hnode] at hid3
    simp only [Option.map_some, Option.get!_some, interpretNodeHelper] at hid3
    have hlive := hall id ⟨hc1, hc2, hid1, hid2, by rw [hc3]; rfl⟩
    rw [hnode] at hlive
    have hrs : node.recvreq.isSome = false := by
      cases hr : node.recvreq <;> simp_all
    replace hlive :=
        hlive.resolve_right (by simp only [Option.get!_some, hrs]; simp)
    set evts := pendingRequestsBetween codec st.sched.pendingm
      (interpretParams st.nodes).client id
      with hevts
    have hne : (eventsCreated evts).card ≠ 0 := by
      simp only [eventsCreated, ne_eq, Finset.card_eq_zero,
          Finset.image_eq_empty]
      exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hlive)
    have hmin := Set_.min_spec (eventsCreated evts)
    simp only [hne, ↓reduceIte] at hmin
    obtain ⟨hmem, -⟩ := hmin
    obtain ⟨evt0, hevt0, hcr⟩ := Finset.mem_image.mp hmem
    have hb : Set_.min_ (eventsCreated evts) ∈
        clientPendingRequestBounds codec st.nodes st.sched.pendingm := by
      simp only [clientPendingRequestBounds]
      refine Finset.mem_image.mpr ⟨id, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hid1, hid2, by rw [hnode]; simpa using hid3⟩
    have hmax := Set_.max_spec
        (clientPendingRequestBounds codec st.nodes st.sched.pendingm)
    simp only [Finset.card_ne_zero.mpr ⟨_, hb⟩, ↓reduceIte] at hmax
    have hle := hmax.2
    simp only [Set_.boundedMore, decide_eq_true_eq] at hle
    have hle' := hle _ hb
    simp only [hevts, pendingRequestsBetween, Finset.mem_filter] at hevt0
    have hdel := htick.1 evt0 ⟨hevt0.1, by rw [hevt0.2.2.1]; exact hid1⟩
    have hdel' : st.sched.time ≤ Set_.min_ (eventsCreated evts) +
        st.sched.delay := by rw [← hcr]; exact hdel
    exact Nat.lt_succ_of_le (le_trans hdel' (Nat.add_le_add_right hle' _))
  · rintro ⟨hst, hct, hss⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hss
    obtain ⟨hc1, hc2, hc3⟩ := hclient v hv
    have htd := htick.2 (interpretParams st.nodes).client ⟨hst, hc1⟩
    have hni := hinv.2.1 _ ⟨hc1, hc2⟩
    have heq := hni.2.2.2.2.2.2.2.2.2.2.2.1 ⟨htd.1, by rw [hc3]; rfl⟩
    simp only [interpretTimer, hc1, hc2, and_self, ↓reduceIte, Option.get!_some]
    rw [← heq]
    exact htd.2

end ClientRemoveNetwork
