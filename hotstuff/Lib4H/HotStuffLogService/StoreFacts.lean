import Lib4H.HotStuffLogService.JoinFacts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace StoreFacts

open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue PhaseRunsFetch JoinFacts

variable {M CS P1 P2 Nonce : Type}

theorem grows_of_inv {P PL PC : AbstractChainState.QC → Prop}
    (pcall : AbstractChainState.PrivateCall) (crypto : Cryptosystem Nonce)
    (S : AbstractChainState.State P2) (T : AbstractChainState.Transition P2 Nonce)
    (id : NodeID) (node : CsNode) (hn : AbstractChainState.Inv P PL PC node) :
    AbstractChainState.Grows node (AbstractChainState.nextNode pcall crypto S T id node) := by
  have hn' : AbstractChainState.Inv (fun _ => True) (fun _ => True) (fun _ => True) node :=
    ⟨hn.1,
     { prepareQC := fun _ _ => trivial,
       lockedQC := fun _ _ => ⟨trivial, trivial⟩,
       commitQC := fun _ _ => ⟨trivial, trivial, trivial⟩,
       certs := fun _ _ _ => trivial,
       store := fun v b h => by
         obtain ⟨cv, -, h1, h2⟩ := hn.2.store v b h
         exact ⟨cv, trivial, h1, h2⟩
       decided := ⟨fun _ _ => ⟨trivial, trivial, trivial⟩,
         fun _ _ => ⟨trivial, trivial, trivial⟩, hn.2.decided.2.2.1, hn.2.decided.2.2.2⟩ }⟩
  exact (AbstractChainState.nextNode_inv pcall crypto S T id node hn'
    (fun _ _ _ _ _ =>
      { proposalQC := fun _ _ => trivial,
        prepared := fun _ _ => trivial,
        precommitted := fun _ _ => ⟨trivial, trivial⟩,
        committed := fun _ _ => ⟨trivial, trivial, trivial⟩,
        enteredQC := fun _ _ => trivial,
        checked := fun _ _ _ => trivial,
        commitChecked := fun _ _ _ => ⟨trivial, trivial, trivial⟩ })).2

theorem storeCert {wf : Runtime.Message → Bool}
    {chpc : AbstractChain.PrivateCall P1}
    {st : State P1 P2} {node : Node} (hI : NodeInvar wf chpc st node)
    {v : View} {b : Block} (h : node.first.second.store.get? v = some b) :
    st.extra.first.first.certified v = some b := by
  obtain ⟨cv, hP, hv, hb⟩ := hI.1.2.store v b h
  have := hP.2.2
  rw [hv] at this
  exact this.trans hb

theorem missingFrom_chain (cert : View → Option Block) (store : Dafny.Map View Block)
    (t : Nat) (hst : ∀ v b, store.get? v = some b → cert v = some b)
    (hwf : AbstractChain.ChainWellFormed cert) :
    ∀ k (blk : Block) (w pv : View), blk.height = k → cert w = some blk →
      AbstractChainState.missingFrom store blk t = some pv →
      ∃ pb, cert pv = some pb ∧ store.get? pv = none ∧ t ≤ pb.height ∧
        pb.height < blk.height ∧ AbstractChain.Extends cert w blk pv := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro blk w pv hk hc hm
  rw [AbstractChainState.missingFrom] at hm
  by_cases h1 : blk.height ≤ t
  · rw [if_pos h1] at hm; cases hm
  rw [if_neg h1] at hm
  have hpo := hwf w blk hc
  unfold AbstractChain.ParentOk at hpo
  cases hp : blk.parentView with
  | none => simp only [hp] at hm; cases hm
  | some p =>
    simp only [hp] at hm hpo
    obtain ⟨-, pb, hcp, hhp⟩ := hpo
    cases hs : store.get? p with
    | none =>
      simp only [hs, Option.some.injEq] at hm
      subst hm
      exact ⟨pb, hcp, hs, by omega, by omega, .parent w blk p pb p hp hcp (.refl p pb)⟩
    | some pb' =>
      have h2 := hst p pb' hs
      rw [hcp] at h2
      obtain rfl := Option.some.inj h2
      simp only [hs] at hm
      rw [dif_pos (by omega)] at hm
      obtain ⟨pb2, e1, e2, e3, e4, e5⟩ := ih pb.height (by omega) pb p pv rfl hcp hm
      exact ⟨pb2, e1, e2, e3, by omega, .parent w blk p pb pv hp hcp e5⟩

def targetH (cs : CsNode) : Nat :=
  match cs.target with
  | some q => match HotStuffBlock.blockOfValue q.2 with
    | some b => b.height
    | none => 0
  | none => 0

theorem clNext_cases (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (id : NodeID)
    (node : AbstractRClients.Node) :
    AbstractRClients.nextNode pcall crypto S T id node = node ∨
      ∃ c l, T.base = .local_ id c l := by
  unfold AbstractRClients.nextNode
  cases hb : T.base with
  | global g => exact Or.inl rfl
  | local_ d c l =>
    by_cases hid : id = d
    · subst hid; exact Or.inr ⟨c, l, rfl⟩
    · exact Or.inl (if_neg hid)

def NoReleaseK0H (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (k0 : RClientsAPI.Key) : Prop :=
  ∀ id node, HonestNode st.nodes id node → k0 ∈ node.second.arrivals →
    ∀ c l, (JoinStep.clTr wf crypto codec st tr qy).base = .local_ id c l →
      ¬ Released (AbstractRClients.stepped (clSt st).extra.params node.second
        c).2.2 (c.decided ()) k0

theorem nodeDecidedSound_next_edge (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (h : NodeDecidedSound reqValue st) :
    NodeDecidedSound reqValue (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' hn' x hx
  obtain ⟨n, hn, -, -, e⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hdk := decidedKept_next reqValue wf pcall0 crypto codec st tr qy
    (certKept_next wf pcall0 crypto codec st tr qy)
  rw [e] at hx
  rcases clNext_cases (clPC pcall0 codec) crypto (clSt st)
      (JoinStep.clTr wf crypto codec st tr qy) id n.second with e' | ⟨c, l, hb⟩
  · rw [e'] at hx
    exact hdk x (h id n hn x hx)
  · refine hdk x (dq_nextNode _ _ _ _ _ _ (DecidedKey reqValue (Ex st))
      (h id n hn) ?_ x hx)
    intro y hr
    unfold DecidesAt at hr
    rw [hb] at hr
    exact releasedDecidedH wf pcall0 crypto codec st tr qy hinv hqv id c l hb
      n hn y (Or.inr hr)

def NT {C NN : Type} (b : EnumeratedNetwork.Transition C NN) (d : NodeID) : Prop :=
  ∃ c l, b = .local_ d c l ∧ ∀ t, l ≠ .timeout t

theorem nt_lockstep1 {NN M1 M2 C1 C2 : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (d d' : NodeID) (C : JoinProgram2Sum.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    NT (AbstractProtocol2Sum.lockstep1 codec (.local_ d' C l)) d ↔ NT (.local_ d' C l) d := by
  cases l with
  | interrupt => simp [NT, AbstractProtocol2Sum.lockstep1]
  | timeout t => simp [NT, AbstractProtocol2Sum.lockstep1]
  | message cr s m p =>
    simp only [AbstractProtocol2Sum.lockstep1]
    split <;> simp [NT]

theorem nt_lockstep2 {NN M1 M2 C1 C2 : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (d d' : NodeID) (C : JoinProgram2Sum.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    NT (AbstractProtocol2Sum.lockstep2 codec (.local_ d' C l)) d ↔ NT (.local_ d' C l) d := by
  cases l with
  | interrupt => simp [NT, AbstractProtocol2Sum.lockstep2]
  | timeout t => simp [NT, AbstractProtocol2Sum.lockstep2]
  | message cr s m p =>
    simp only [AbstractProtocol2Sum.lockstep2]
    split <;> simp [NT]

theorem nt_wrap {C S N NN : Type} (ctx0 : C) (st : ProofBuilder.AbstractState S N)
    (d d' : NodeID) (c : C) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ c', AbstractProtocol2Sum.wrapTransition ctx0 st (.local_ d' c l) = .local_ d' c' l := by
  dsimp only [AbstractProtocol2Sum.wrapTransition]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem nt_join1 {NN M1 M2 C1 C2 S N : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2) (st : ProofBuilder.AbstractState S N)
    (b : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN) (d : NodeID) :
    NT (AbstractProtocol2Sum.lockstep1 codec (AbstractProtocol2Sum.wrapTransition ctx0 st b)) d ↔
      NT b d := by
  rcases b with ⟨g⟩ | ⟨d', c, l⟩
  · simp [NT, AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.wrapTransition]
  · obtain ⟨c', e⟩ := nt_wrap ctx0 st d d' c l
    rw [e, nt_lockstep1]
    simp [NT]

theorem nt_join2 {NN M1 M2 C1 C2 S N : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2) (st : ProofBuilder.AbstractState S N)
    (b : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN) (d : NodeID) :
    NT (AbstractProtocol2Sum.lockstep2 codec (AbstractProtocol2Sum.wrapTransition ctx0 st b)) d ↔
      NT b d := by
  rcases b with ⟨g⟩ | ⟨d', c, l⟩
  · simp [NT, AbstractProtocol2Sum.lockstep2, AbstractProtocol2Sum.wrapTransition]
  · obtain ⟨c', e⟩ := nt_wrap ctx0 st d d' c l
    rw [e, nt_lockstep2]
    simp [NT]

end StoreFacts

end HotStuffLogServiceRestriction
