import Lib4H.HotStuffLogService.Defs

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

theorem honest_nodes1 {N1 N2 : Type}
    {nodes : List (Option (JoinProgram2Sum.X2 N1 N2))} {id : NodeID}
    {n : JoinProgram2Sum.X2 N1 N2} (h : HonestNode nodes id n) :
    HonestNode (AbstractProtocol2Sum.nodes1 nodes) id n.first := by
  rw [honestNode_iff_getElem!] at h ⊢
  rw [AbstractProtocol2Sum.nodes1_getElem!, h]; rfl

theorem honest_nodes2 {N1 N2 : Type}
    {nodes : List (Option (JoinProgram2Sum.X2 N1 N2))} {id : NodeID}
    {n : JoinProgram2Sum.X2 N1 N2} (h : HonestNode nodes id n) :
    HonestNode (AbstractProtocol2Sum.nodes2 nodes) id n.second := by
  rw [honestNode_iff_getElem!] at h ⊢
  rw [AbstractProtocol2Sum.nodes2_getElem!, h]; rfl

theorem honest_semiInterpret {Message E1 N1 N2 : Type}
    {refn : Codec.Bytes Message → ProofBuilder.AbstractState E1 N1 → NodeID →
      N1 → N2}
    {codec : Codec.Bytes Message} {st : ProofBuilder.AbstractState E1 N1}
    {id : NodeID} {m : N2}
    (h : HonestNode (ProofBuilder.semiInterpretNodes refn codec st) id m) :
    ∃ n, HonestNode st.nodes id n ∧ m = refn codec st id n := by
  have hl : id < st.nodes.length := by
    have := (HonestNode.lt h)
    simpa [ProofBuilder.semiInterpretNodes] using this
  unfold HonestNode at h
  simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.gen,
    List.getElem?_ofFn] at h
  rw [dif_pos hl] at h
  simp only [Option.some.injEq] at h
  revert h
  generalize hn : st.nodes[id] = o
  cases o with
  | none => intro h; simp at h
  | some n =>
    intro h
    simp only [Option.some.injEq] at h
    exact ⟨n, by simp [HonestNode, hl, hn], h.symm⟩

theorem paramsMatch_init {M CS P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (st : State P1 P2)
    (hi : ProofBuilder.InitAt
      (ProofBuilder.mapParams HotStuffLogServiceImplementation.pp params)
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Init pcall0
        (ProofBuilder.mapParams HotStuffLogServiceImplementation.pp params))
      st) :
    ProofBuilder.Params.PublicAt
      ReplicatedLogServiceAPI.Parameters.toPublicParameters
      (interpretParams st) params := by
  have h2 := hi.2.2.2
  intro i a ha
  have hh : HonestNode (JoinNetwork2.computeParams1
      (ProofBuilder.mapParams HotStuffLogServiceImplementation.pp params)) i
      (HotStuffLogServiceImplementation.pp a).2 := by
    simp only [ProofBuilder.Params.computeParams1_map,
      ProofBuilder.Params.mapParams_map, List.map_map, Option.map_comp_map]
    exact honestNode_map.2 ⟨a, ha, rfl⟩
  exact congrArg RClientsAPI.PublicParameters.toLS (h2.1 i _ hh)

def ChildInit {M CS P1 P2 : Type}
    (pcall0 : PrePrivateCall M CS CL P1 P2) (st : State P1 P2) : Prop :=
  AbstractChain.Init pcall0.first.first (chainSt st) ∧ AbstractChainState.Init (csSt st) ∧
  AbstractRClients.Init (clSt st)

theorem decidedBlock_none_of {P1 : Type} {extra : AbstractChain.ExtraState P1}
    (h : ∀ w, extra.committed w = false) (n : Nat) :
    decidedBlock extra n = none := by
  unfold decidedBlock
  rw [dif_neg]
  rintro ⟨b, w, _, _, hc, _⟩
  simp [h w] at hc

theorem logOf_init {P1 P2 : Type} (value : ViewProof → ProtocolDefinitions.Value)
    {st : State P1 P2} (h : ∀ w, st.extra.first.first.committed w = false) :
    logOf value st = fun _ => none := by
  funext n
  unfold logOf
  rw [decidedBlock_none_of h]
  split <;> rfl

theorem node_init {M CS P1 P2 : Type}
    {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st)
    {id : NodeID} {node : Node} (hn : HonestNode st.nodes id node) :
    node.first.first = AbstractChain.initNode ∧
    node.first.second = AbstractChainState.initNode ∧
    node.second = AbstractRClients.initNode :=
  ⟨hi.1.1 id _ (honest_nodes1 (honest_nodes1 hn)),
   hi.2.1.1 id _ (honest_nodes2 (honest_nodes1 hn)),
   hi.2.2 id _ (honest_nodes2 hn)⟩

theorem sendBlock_init {P1 P2 : Type} {M : Type} {pc : _}
    {st : State P1 P2}
    (hi : AbstractChain.Init (Message := View × M) pc (chainSt st)) (w : View) :
    sendBlock st.extra.first.first w = none := by
  have := hi.2.2.1 w
  simp only [chainSt, AbstractProtocol2Sum.state1,
    Option.isNone_iff_eq_none] at this
  simp [sendBlock, this]

theorem invar_init {M CS P1 P2 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) {st : State P1 P2}
    (hi : ChildInit pcall0 st) : Invar wf pcall0 crypto codec st := by
  have hsb := sendBlock_init hi.1
  obtain ⟨⟨_, _, hsend, hcert, hpre, hcom, _⟩, _, _⟩ := hi
  have hcert' : ∀ w, st.extra.first.first.certified w = none := fun w => by
    have := hcert w
    simpa [chainSt, AbstractProtocol2Sum.state1] using this
  have hcom' : ∀ w, st.extra.first.first.committed w = false := hcom
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro w b hb; simp [hcert' w] at hb
  · intro v u b hv; simp [hcom' v] at hv
  · intro w hw
    have h1 := hpre w; have h2 := hcom' w
    simp only [chainSt, AbstractProtocol2Sum.state1] at h1
    simp [h1, h2] at hw
  · intro n b b' hb
    obtain ⟨w, _, _, hc, _⟩ := hb
    simp [hcom' w] at hc
  · exact ⟨fun w b rq hb => by simp [hcert' w] at hb,
      fun w b rq hb => by simp [hsb w] at hb⟩
  · intro id node hn
    obtain ⟨h1, h2, h3⟩ := node_init ⟨⟨‹_›, ‹_›, hsend, hcert, hpre, hcom, ‹_›⟩,
      ‹_›, ‹_›⟩ hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [h2]; exact AbstractChainState.inv_initNode _ _ _
    · intro w qc hq
      simp [h1, AbstractChain.initNode, AbstractChain.initViewNode] at hq
    · intro w hw
      simp [h1, AbstractChain.initNode, AbstractChain.initViewNode] at hw
    · intro w b rq hb
      rcases hb with hb | hb
      · simp [h1, AbstractChain.initNode, AbstractChain.initViewNode] at hb
      · simp [hsb w] at hb
    · intro w p hw hp
      rw [h2] at hp
      simp [AbstractChainState.entryProof, AbstractChainState.initNode, hw] at hp
    · intro n hn'
      rw [h2] at hn'
      simp [AbstractChainState.initNode] at hn'
    · intro n v hv
      rw [h3] at hv
      simp [AbstractRClients.initNode, ExecutionLedger.init, Dafny.Map.empty]
        at hv
    · intro k hk
      rw [h3] at hk
      simp [AbstractRClients.initNode, Dafny.Map.empty] at hk

theorem vouchedOf_init {M CS P1 P2 : Type}
    {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : vouchedOf st = ∅ := by
  have hsb := sendBlock_init hi.1
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  rcases hx with ⟨h, node, hn, k, hk, -⟩ | ⟨h, node, w, b, rq, hn, hb, -⟩ |
      ⟨w, b, rq, hb, -⟩ | ⟨w, b, rq, hb, -⟩
  · rw [(node_init hi hn).2.2] at hk
    simp [AbstractRClients.initNode, Dafny.Map.empty] at hk
  · rw [(node_init hi hn).1] at hb
    simp [AbstractChain.initNode, AbstractChain.initViewNode] at hb
  · simp [hsb w] at hb
  · have := hi.1.2.2.2.1 w
    simp only [chainSt, AbstractProtocol2Sum.state1,
      Option.isNone_iff_eq_none] at this
    simp [this] at hb

theorem childInit_of {M CS P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (cparams : List (Option Parameters3)) {st : State P1 P2}
    (hi : ProofBuilder.InitAt cparams
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Init pcall0 cparams) st) :
    ChildInit pcall0 st :=
  ⟨hi.2.2.1.2.1.2, hi.2.2.1.2.2.2, hi.2.2.2.2⟩

def RecordsLinked (cparams : List (Option Parameters3)) : Prop :=
  ∀ i (c : Parameters3), HonestNode cparams i c → c.2.leader0 = c.1.1.leader0

theorem recordsLinked_pp (params : List (Option ImplParameters)) :
    RecordsLinked (ProofBuilder.mapParams HotStuffLogServiceImplementation.pp params) := by
  intro i c hc
  simp only [ProofBuilder.Params.mapParams_map] at hc
  obtain ⟨a, -, rfl⟩ := _root_.honestNode_map.1 hc
  rfl

def InitLinked {M CS P1 P2 Nonce : Type} (pcall0 : PrePrivateCall M CS CL P1 P2)
    (st : State P1 P2) : Prop :=
  ∃ cparams : List (Option Parameters3),
    ProofBuilder.InitAt cparams
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Init pcall0 cparams) st ∧
    RecordsLinked cparams

theorem initLinked_of {M CS P1 P2 Nonce : Type} (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) {st : State P1 P2}
    (hi : ProofBuilder.InitAt
      (ProofBuilder.mapParams HotStuffLogServiceImplementation.pp params)
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Init pcall0
        (ProofBuilder.mapParams HotStuffLogServiceImplementation.pp params))
      st) :
    InitLinked (Nonce := Nonce) pcall0 st :=
  ⟨_, hi, recordsLinked_pp params⟩

theorem state_condition {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) :
    let ee := refinement wf pcall0 params crypto
    let cvx := childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)
    let avx := aVx (M := M) (CS := CS) (P1 := P1) (P2 := P2) (Nonce := Nonce)
      wf
    let cparams :=
      ProofBuilder.mapParams HotStuffLogServiceImplementation.pp params
    ProofBuilder.TransparentSemiReducedConditionsState crypto codec ee.refst
      ee.refn ee.Invar (ProofBuilder.InitAt cparams (cvx.Init pcall0 cparams))
      (ProofBuilder.PublicInit params
        (avx.Init (interpretPrivateCall wf pcall0) params))
      cvx.Tickp avx.Tickp := by
  intro ee cvx avx cparams st
  refine ⟨fun hi => ?_, fun _ => trivial⟩
  have hc := childInit_of (Nonce := Nonce) pcall0 cparams hi
  have hlog := logOf_init reqValue hc.1.2.2.2.2.2.1
  refine ⟨invar_init wf pcall0 crypto codec hc,
    paramsMatch_init (Nonce := Nonce) pcall0 params st hi, ?_, hlog, ?_,
    vouchedOf_init hc, ?_⟩
  · intro id m hm
    obtain ⟨n, hn, rfl⟩ := honest_semiInterpret hm
    have h3 := (node_init hc hn).2.2
    show ({ ledger := n.second.ledger, held := n.second.held.keys } :
      HSLedgerLogService.Node) = _
    rw [h3]; rfl
  · show checkpointsOf st = ∅
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨h, node, hn, hx⟩ := hx
    rw [(node_init hc hn).2.2] at hx
    simp [AbstractRClients.initNode] at hx
  · show vouchedValsOf st = ∅
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    rcases hx with ⟨p, hp⟩ | ⟨n, hn⟩
    · rw [vouchedOf_init hc] at hp; exact hp
    · rw [hlog] at hn; simp at hn
