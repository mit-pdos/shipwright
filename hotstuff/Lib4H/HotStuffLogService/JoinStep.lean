import Lib4H.HotStuffLogService.Init

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace JoinStep

theorem next_extra_cases {E T N C Nonce : Type}
    (tickOk : ProofBuilder.AbstractState E N → Prop)
    (ne : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → E)
    (nn : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (st : ProofBuilder.AbstractState E N)
    (tr : AbstractNetwork.Transition C Nonce T) :
    (ProofBuilder.next tickOk ne nn st tr).extra = st.extra ∨
      (ProofBuilder.next tickOk ne nn st tr).extra = ne st tr := by
  unfold ProofBuilder.next
  split_ifs
  · exact Or.inl rfl
  · rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · cases g <;> simp
    · simp

theorem next_honest_cases {E T N C Nonce : Type}
    (tickOk : ProofBuilder.AbstractState E N → Prop)
    (ne : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → E)
    (nn : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (st : ProofBuilder.AbstractState E N)
    (tr : AbstractNetwork.Transition C Nonce T) {id : NodeID} {n' : N}
    (h : HonestNode (ProofBuilder.next tickOk ne nn st tr).nodes id n') :
    ∃ n, HonestNode st.nodes id n ∧
      (((∃ d c l, tr.base = .local_ d c l) ∧ n' = nn st tr id n) ∨
       ((∃ g, tr.base = .global g) ∧ n' = n)) := by
  unfold ProofBuilder.next at h
  split_ifs at h with ht
  · refine ⟨n', h, Or.inr ⟨?_, rfl⟩⟩
    rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · exact ⟨g, rfl⟩
    · simp at ht
  · rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · cases g <;> simp at h <;> exact ⟨n', h, Or.inr ⟨⟨_, rfl⟩, rfl⟩⟩
    · simp only at h
      have hl : id < st.nodes.length := by
        have := HonestNode.lt h
        simpa [ProofBuilder.nextNodes] using this
      unfold HonestNode at h
      simp only [ProofBuilder.nextNodes, Dafny.Seq.gen,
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
        exact ⟨n, by simp [HonestNode, hl, hn], Or.inl ⟨⟨d, c, l, rfl⟩, h.symm⟩⟩

variable {M CS P1 P2 Nonce : Type}

noncomputable def innerTr (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :=
  AbstractProtocol2Sum.transition1 codec
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0 st (rTr wf crypto codec tr qy)

noncomputable def chainTr (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    AbstractChain.Transition P1 Nonce :=
  AbstractProtocol2Sum.transition1 (AbstractProtocol2Sum.codec1 codec)
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0.first (AbstractProtocol2Sum.state1 st)
    (innerTr wf crypto codec st tr qy)

noncomputable def csTr (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    AbstractChainState.Transition P2 Nonce :=
  AbstractProtocol2Sum.transition2 (AbstractProtocol2Sum.codec1 codec)
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0.first (AbstractProtocol2Sum.state1 st)
    (innerTr wf crypto codec st tr qy)

noncomputable def clTr (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    AbstractRClients.Transition Nonce :=
  AbstractProtocol2Sum.transition2 codec
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0 st (rTr wf crypto codec tr qy)

theorem childExtra_eq (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).extra' crypto codec pcall0 st
      (rTr wf crypto codec tr qy) =
    { first :=
        { first := AbstractChain.nextBase (chainPC pcall0 codec) crypto
            (chainSt st) (chainTr wf crypto codec st tr qy),
          second := AbstractChainState.nextBase (csPC pcall0 codec) crypto
            (csSt st) (csTr wf crypto codec st tr qy) },
      second := st.extra.second } := rfl

theorem childNode_eq (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (id : NodeID)
    (n : Node) :
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).node' crypto codec pcall0 st
      (rTr wf crypto codec tr qy) id n =
    { first :=
        { first := AbstractChain.nextNode (chainPC pcall0 codec) crypto
            (chainSt st) (chainTr wf crypto codec st tr qy) id n.first.first,
          second := AbstractChainState.nextNode (csPC pcall0 codec) crypto
            (csSt st) (csTr wf crypto codec st tr qy) id n.first.second },
      second := AbstractRClients.nextNode (clPC pcall0 codec) crypto (clSt st)
        (clTr wf crypto codec st tr qy) id n.second } := rfl

theorem nextState_extra_cases (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    let st' := nextState wf pcall0 crypto codec st tr qy
    st'.extra = st.extra ∨
    (st'.extra.first.first = AbstractChain.nextBase (chainPC pcall0 codec) crypto
        (chainSt st) (chainTr wf crypto codec st tr qy) ∧
     st'.extra.first.second = AbstractChainState.nextBase (csPC pcall0 codec)
        crypto (csSt st) (csTr wf crypto codec st tr qy) ∧
     st'.extra.second = st.extra.second) := by
  intro st'
  rcases next_extra_cases _ _ _ st (rTr wf crypto codec tr qy) with e | e
  · exact Or.inl e
  · right
    have e' : st'.extra = _ := e
    rw [e', childExtra_eq]
    exact ⟨rfl, rfl, rfl⟩

theorem chain_extra_cases (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    (nextState wf pcall0 crypto codec st tr qy).extra.first.first =
        st.extra.first.first ∨
    (nextState wf pcall0 crypto codec st tr qy).extra.first.first =
        AbstractChain.nextBase (chainPC pcall0 codec) crypto (chainSt st)
          (chainTr wf crypto codec st tr qy) := by
  rcases nextState_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · exact Or.inl (by rw [e])
  · exact Or.inr e.1

theorem cs_extra_cases (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    (nextState wf pcall0 crypto codec st tr qy).extra.first.second =
        st.extra.first.second ∨
    (nextState wf pcall0 crypto codec st tr qy).extra.first.second =
        AbstractChainState.nextBase (csPC pcall0 codec) crypto (csSt st)
          (csTr wf crypto codec st tr qy) := by
  rcases nextState_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · exact Or.inl (by rw [e])
  · exact Or.inr e.2.1

theorem cl_extra_eq (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    (nextState wf pcall0 crypto codec st tr qy).extra.second =
        st.extra.second := by
  rcases nextState_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · rw [e]
  · exact e.2.2

theorem global_components (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (g : _)
    (hg : (rTr (M := M) (CS := CS) wf crypto codec tr qy).base =
      .global g) :
    (chainTr wf crypto codec st tr qy).base = .global g ∧
    (csTr wf crypto codec st tr qy).base = .global g ∧
    (clTr wf crypto codec st tr qy).base = .global g := by
  simp only [chainTr, csTr, clTr, innerTr, AbstractProtocol2Sum.transition1,
    AbstractProtocol2Sum.transition2, AbstractProtocol2Sum.wrapTransition,
    AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2, hg,
    and_self]

theorem nextState_honest (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) {id : NodeID}
    {node' : Node}
    (h : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id node') :
    ∃ node, HonestNode st.nodes id node ∧
      node'.first.first = AbstractChain.nextNode (chainPC pcall0 codec) crypto
        (chainSt st) (chainTr wf crypto codec st tr qy) id node.first.first ∧
      node'.first.second = AbstractChainState.nextNode (csPC pcall0 codec) crypto
        (csSt st) (csTr wf crypto codec st tr qy) id node.first.second ∧
      node'.second = AbstractRClients.nextNode (clPC pcall0 codec) crypto
        (clSt st) (clTr wf crypto codec st tr qy) id node.second := by
  obtain ⟨n, hn, hc⟩ := next_honest_cases _ _ _ st _ h
  refine ⟨n, hn, ?_⟩
  rcases hc with ⟨_, e⟩ | ⟨⟨g, hg⟩, e⟩
  · rw [e, childNode_eq]
    exact ⟨rfl, rfl, rfl⟩
  · subst e
    obtain ⟨h1, h2, h3⟩ := global_components wf crypto codec st tr qy g hg
    refine ⟨?_, ?_, ?_⟩
    · simp only [AbstractChain.nextNode, h1]
    · simp only [AbstractChainState.nextNode, h2]
    · simp only [AbstractRClients.nextNode, h3]

theorem next_extra_cases' {E T N C Nonce : Type}
    (tickOk : ProofBuilder.AbstractState E N → Prop)
    (ne : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → E)
    (nn : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (st : ProofBuilder.AbstractState E N)
    (tr : AbstractNetwork.Transition C Nonce T) :
    ((ProofBuilder.next tickOk ne nn st tr).extra = st.extra ∧
      ∃ g, tr.base = .global g) ∨
      (ProofBuilder.next tickOk ne nn st tr).extra = ne st tr := by
  unfold ProofBuilder.next
  split_ifs with ht
  · left; refine ⟨rfl, ?_⟩
    rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · exact ⟨g, rfl⟩
    · simp at ht
  · rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · cases g <;> simp
    · simp

theorem chain_extra_eq (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    (nextState wf pcall0 crypto codec st tr qy).extra.first.first =
      AbstractChain.nextBase (chainPC pcall0 codec) crypto (chainSt st)
        (chainTr wf crypto codec st tr qy) := by
  rcases next_extra_cases' _ _ _ st (rTr wf crypto codec tr qy) with
    ⟨e, g, hg⟩ | e
  · have e' : (nextState wf pcall0 crypto codec st tr qy).extra = st.extra := e
    rw [e']
    have h1 := (global_components wf crypto codec st tr qy g hg).1
    simp only [AbstractChain.nextBase, h1]
    rfl
  · have e' : (nextState wf pcall0 crypto codec st tr qy).extra = _ := e
    rw [e', childExtra_eq]

theorem lockstep1_local' {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : NodeID)
    (X : JoinProgram2Sum.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ l', AbstractProtocol2Sum.lockstep1 codec (.local_ d X l) =
      .local_ d X.first l' := by
  cases l with
  | interrupt => exact ⟨_, rfl⟩
  | timeout t => exact ⟨_, rfl⟩
  | message created src msg presigs =>
    simp only [AbstractProtocol2Sum.lockstep1]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem transition1_local {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
      (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
      (JoinProgram2Sum.X2 T1 T2)) {d : NodeID} {c : C1}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : (AbstractProtocol2Sum.transition1 codec ctx0 st tr).base =
      .local_ d c l)
    {n : JoinProgram2Sum.X2 N1 N2} (hn : HonestNode st.nodes d n) :
    ∃ C l0, tr.base = .local_ d C l0 ∧ c = C.first := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d', C, l0⟩
  · simp [AbstractProtocol2Sum.transition1,
      AbstractProtocol2Sum.wrapTransition, AbstractProtocol2Sum.lockstep1] at h
  · simp only [AbstractProtocol2Sum.transition1,
      AbstractProtocol2Sum.wrapTransition] at h
    split_ifs at h with hc
    · obtain ⟨l', e⟩ := lockstep1_local' codec d' C l0
      rw [e] at h
      cases h
      exact ⟨C, l0, rfl, rfl⟩
    · obtain ⟨l', e⟩ := lockstep1_local' codec d' ctx0 l0
      rw [e] at h
      cases h
      exact absurd ⟨HonestNode.lt hn, HonestNode.isSome hn⟩ hc

theorem lockstep2_local' {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : NodeID)
    (X : JoinProgram2Sum.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ l', AbstractProtocol2Sum.lockstep2 codec (.local_ d X l) =
      .local_ d X.second l' := by
  cases l with
  | interrupt => exact ⟨_, rfl⟩
  | timeout t => exact ⟨_, rfl⟩
  | message created src msg presigs =>
    simp only [AbstractProtocol2Sum.lockstep2]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem transition2_local {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
      (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
      (JoinProgram2Sum.X2 T1 T2)) {d : NodeID} {c : C2}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : (AbstractProtocol2Sum.transition2 codec ctx0 st tr).base =
      .local_ d c l)
    {n : JoinProgram2Sum.X2 N1 N2} (hn : HonestNode st.nodes d n) :
    ∃ C l0, tr.base = .local_ d C l0 ∧ c = C.second := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d', C, l0⟩
  · simp [AbstractProtocol2Sum.transition2,
      AbstractProtocol2Sum.wrapTransition, AbstractProtocol2Sum.lockstep2] at h
  · simp only [AbstractProtocol2Sum.transition2,
      AbstractProtocol2Sum.wrapTransition] at h
    split_ifs at h with hc
    · obtain ⟨l', e⟩ := lockstep2_local' codec d' C l0
      rw [e] at h
      cases h
      exact ⟨C, l0, rfl, rfl⟩
    · obtain ⟨l', e⟩ := lockstep2_local' codec d' ctx0 l0
      rw [e] at h
      cases h
      exact absurd ⟨HonestNode.lt hn, HonestNode.isSome hn⟩ hc

theorem rTrCtx_at (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {d : NodeID} {C : Context} {l0 : EnumeratedNetwork.LocalTransition Nonce}
    (hb0 : (rTr (M := M) (CS := CS) wf crypto codec tr qy).base =
      .local_ d C l0)
    {n : Node} (hn : HonestNode st.nodes d n) :
    ∃ q trctx, qy = some q ∧ tr.base = .local_ d trctx l0 ∧
      C = HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx ∧
      AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.first ∧
      AbstractChainState.QueryValidHelper
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.second
        n.first.second ∧
      AbstractRClients.QueryValidHelper (clSt st) d q.second n.second := by
  rcases htb : tr.base with ⟨g⟩ | ⟨d', trctx, l'⟩
  · simp [rTr, ProofBuilder.restrictTransition, htb] at hb0
  · have hrt : (rTr (M := M) (CS := CS) wf crypto codec tr qy).base =
        ProofBuilder.restrictTransition (HotStuffLogServiceImplementation.context wf)
          crypto codec (childSpec (M := M) (CS := CS) (P1 := P1)
            (P2 := P2) (Nonce := Nonce)).ctx0 qy tr.base := rfl
    rw [hrt, htb] at hb0
    obtain ⟨q, rfl⟩ : ∃ q, qy = some q := by
      have : d' < st.nodes.length ∧ st.nodes[d']!.isSome = true := by
        simp only [ProofBuilder.restrictTransition] at hb0
        cases hb0
        exact ⟨HonestNode.lt hn, HonestNode.isSome hn⟩
      have := hqv.1.1 (by rw [htb]; exact this)
      exact Option.isSome_iff_exists.1 this
    simp only [ProofBuilder.restrictTransition] at hb0
    cases hb0
    have hQ := hqv.2 q rfl
    rw [htb] at hQ
    refine ⟨q, trctx, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · exact hQ.1.1
    · have h2 : AbstractChainState.QueryValid (csSt st) d _ q.first.second :=
        hQ.1.2
      unfold AbstractChainState.QueryValid at h2
      have hh : HonestNode (csSt st).nodes d n.first.second :=
        honest_nodes2 (honest_nodes1 hn)
      rw [ifHonest_of_honestNode hh] at h2
      exact h2
    · have h3 : AbstractRClients.QueryValid (clPC pcall0 codec)
          (clCodec codec) (clSt st) d q.second := hQ.2
      unfold AbstractRClients.QueryValid at h3
      have hh : HonestNode (clSt st).nodes d n.second := honest_nodes2 hn
      rw [ifHonest_of_honestNode hh] at h3
      exact h3.1

theorem chainCtx_at (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {d : NodeID} {c : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : (chainTr wf crypto codec st tr qy).base = .local_ d c l)
    {n : Node} (hn : HonestNode st.nodes d n) :
    ∃ q trctx l0, qy = some q ∧ tr.base = .local_ d trctx l0 ∧
      c = (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first ∧
      AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.first ∧
      AbstractChainState.QueryValidHelper
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.second
        n.first.second ∧
      AbstractRClients.QueryValidHelper (clSt st) d q.second n.second := by
  obtain ⟨C1, l1, hb1, hc1⟩ := transition1_local _ _ _ _ h (honest_nodes1 hn)
  obtain ⟨C, l0, hb0, hc0⟩ := transition1_local _ _ _ _ hb1 hn
  obtain ⟨q, trctx, hq, htb, hC, h1, h2, h3⟩ :=
    rTrCtx_at wf pcall0 crypto codec st tr qy hqv hb0 hn
  exact ⟨q, trctx, l0, hq, htb, by rw [hc1, hc0, hC], h1, h2, h3⟩

theorem csCtx_at (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {d : NodeID} {c : ChainStateAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : (csTr wf crypto codec st tr qy).base = .local_ d c l)
    {n : Node} (hn : HonestNode st.nodes d n) :
    ∃ q trctx l0, qy = some q ∧ tr.base = .local_ d trctx l0 ∧
      c = (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.second ∧
      AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.first ∧
      AbstractChainState.QueryValidHelper
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.second
        n.first.second ∧
      AbstractRClients.QueryValidHelper (clSt st) d q.second n.second := by
  obtain ⟨C1, l1, hb1, hc1⟩ := transition2_local _ _ _ _ h (honest_nodes1 hn)
  obtain ⟨C, l0, hb0, hc0⟩ := transition1_local _ _ _ _ hb1 hn
  obtain ⟨q, trctx, hq, htb, hC, h1, h2, h3⟩ :=
    rTrCtx_at wf pcall0 crypto codec st tr qy hqv hb0 hn
  exact ⟨q, trctx, l0, hq, htb, by rw [hc1, hc0, hC], h1, h2, h3⟩

end JoinStep

end HotStuffLogServiceRestriction
