import Lib4H.HotStuffLogService.Init
import Lib4H.Chain.Invar
import Lib4H.HotStuff.BlockCodec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace InvarChain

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
      (n' = n ∨ ((∃ d c l, tr.base = .local_ d c l) ∧ n' = nn st tr id n)) := by
  unfold ProofBuilder.next at h
  split_ifs at h
  · exact ⟨n', h, Or.inl rfl⟩
  · rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · cases g <;> simp at h <;> exact ⟨n', h, Or.inl rfl⟩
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
        refine ⟨n, by simp [HonestNode, hl, hn], Or.inr ⟨⟨d, c, l, rfl⟩, ?_⟩⟩
        exact h.symm

theorem nextState_extra_cases {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    (nextState wf pcall0 crypto codec st tr qy).extra = st.extra ∨
      (nextState wf pcall0 crypto codec st tr qy).extra =
        (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).extra' crypto codec pcall0 st
          (rTr wf crypto codec tr qy) :=
  next_extra_cases _ _ _ _ _

theorem chain_extra_cases {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    (nextState wf pcall0 crypto codec st tr qy).extra.first.first =
        st.extra.first.first ∨
      ∃ (S : AbstractChain.State P1) (T : AbstractChain.Transition P1 Nonce),
        S.extra = st.extra.first.first ∧
        (nextState wf pcall0 crypto codec st tr qy).extra.first.first =
          AbstractChain.nextBase (chainPC pcall0 codec) crypto S T := by
  rcases nextState_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · exact Or.inl (by rw [e])
  · refine Or.inr ⟨AbstractProtocol2Sum.state1 (AbstractProtocol2Sum.state1 st),
      ?T, rfl, ?_⟩
    swap
    rw [e]
    rfl

theorem chainSafe_next {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (h : ChainSafe st.extra.first.first) :
    ChainSafe (nextState wf pcall0 crypto codec st tr qy).extra.first.first := by
  rcases chain_extra_cases wf pcall0 crypto codec st tr qy with e | ⟨S, T, hS, e⟩
  · rw [e]; exact h
  · rw [e]
    exact AbstractChain.chainInv_nextBase _ crypto S T (hS ▸ h)

theorem chainSafe_next_of_invar {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) :
    ChainSafe (nextState wf pcall0 crypto codec st tr qy).extra.first.first :=
  chainSafe_next wf pcall0 crypto codec st tr qy hinv.1

def ChainGrows {P1 : Type} (pcall : AbstractChain.PrivateCall P1)
    (ex ex' : AbstractChain.ExtraState P1) : Prop :=
  (∀ c v, pcall.checkAny ex.priv c = some v →
    pcall.checkAny ex'.priv c = some v) ∧
  (∀ u b, ex.certified u = some b → ex'.certified u = some b) ∧
  (∀ u, ex.precommitted u = true → ex'.precommitted u = true) ∧
  (∀ u, ex.committed u = true → ex'.committed u = true)

theorem ChainGrows.refl {P1 : Type} (pcall : AbstractChain.PrivateCall P1)
    (ex : AbstractChain.ExtraState P1) : ChainGrows pcall ex ex :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ h => h⟩

theorem chainGrows_nextExtra {P1 Nonce : Type} (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State P1)
    (T : AbstractChain.Transition P1 Nonce) :
    ChainGrows pcall S.extra (AbstractChain.nextExtra pcall crypto S T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c v hc
    simp only [AbstractChain.nextExtra]
    split_ifs with hm
    · rw [hm.1 c (by rw [hc]; rfl), hc]
    · exact hc
  · intro u b hu
    exact AbstractChain.nextExtra_certified_keep pcall crypto S T u b hu
  · intro u hu
    simp [AbstractChain.nextExtra, hu]
  · intro u hu
    simp [AbstractChain.nextExtra, hu]

theorem chainGrows_nextBase {P1 Nonce : Type} (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State P1)
    (T : AbstractChain.Transition P1 Nonce) :
    ChainGrows pcall S.extra (AbstractChain.nextBase pcall crypto S T) := by
  rw [AbstractChain.nextBase_honest]
  split
  · exact ChainGrows.refl _ _
  · split
    · exact chainGrows_nextExtra pcall crypto S T
    · exact ChainGrows.refl _ _

theorem chainGrows_next {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    ChainGrows (chainPC pcall0 codec) st.extra.first.first
      (nextState wf pcall0 crypto codec st tr qy).extra.first.first := by
  rcases chain_extra_cases wf pcall0 crypto codec st tr qy with e | ⟨S, T, hS, e⟩
  · rw [e]; exact ChainGrows.refl _ _
  · rw [e, ← hS]; exact chainGrows_nextBase _ crypto S T

theorem certP_mono {P1 : Type} {pcall : AbstractChain.PrivateCall P1}
    {ex ex' : AbstractChain.ExtraState P1} (hg : ChainGrows pcall ex ex')
    {cv : AbstractChainState.QC} (h : CertP pcall ex cv) : CertP pcall ex' cv := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hg.1 _ _ h1, h2, ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h2
  rw [hb] at h3 ⊢
  exact hg.2.1 _ _ h3

theorem certPL_mono {P1 : Type} {pcall : AbstractChain.PrivateCall P1}
    {ex ex' : AbstractChain.ExtraState P1} (hg : ChainGrows pcall ex ex')
    {cv : AbstractChainState.QC} (h : CertPL ex cv) : CertPL ex' cv := by
  rcases h with h | h
  · exact Or.inl (hg.2.2.1 _ h)
  · exact Or.inr (hg.2.2.2 _ h)

theorem certPC_mono {P1 : Type} {pcall : AbstractChain.PrivateCall P1}
    {ex ex' : AbstractChain.ExtraState P1} (hg : ChainGrows pcall ex ex')
    {cv : AbstractChainState.QC} (h : CertPC ex cv) : CertPC ex' cv :=
  hg.2.2.2 _ h

theorem inv_mono {P PL PC P' PL' PC' : AbstractChainState.QC → Prop}
    (hP : ∀ x, P x → P' x) (hPL : ∀ x, PL x → PL' x)
    (hPC : ∀ x, PC x → PC' x) {n : AbstractChainState.Node}
    (h : AbstractChainState.Inv P PL PC n) :
    AbstractChainState.Inv P' PL' PC' n := by
  obtain ⟨hc, hl⟩ := h
  refine ⟨hc, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun cv h => hP _ (hl.prepareQC cv h)
  · exact fun cv h => let x := hl.lockedQC cv h; ⟨hP _ x.1, hPL _ x.2⟩
  · exact fun cv h => let x := hl.commitQC cv h;
      ⟨hP _ x.1, hPL _ x.2.1, hPC _ x.2.2⟩
  · exact fun v cv h => hP _ (hl.certs v cv h)
  · intro v b h
    obtain ⟨cv, h1, h2, h3⟩ := hl.store v b h
    exact ⟨cv, hP _ h1, h2, h3⟩
  · obtain ⟨d1, d2, d3, d4⟩ := hl.decided
    exact ⟨fun cv h => let x := d1 cv h; ⟨hP _ x.1, hPL _ x.2.1, hPC _ x.2.2⟩,
      fun cv h => let x := d2 cv h; ⟨hP _ x.1, hPL _ x.2.1, hPC _ x.2.2⟩,
      d3, d4⟩

theorem csInv_grow {P1 : Type} {pcall : AbstractChain.PrivateCall P1}
    {ex ex' : AbstractChain.ExtraState P1} (hg : ChainGrows pcall ex ex')
    {n : AbstractChainState.Node}
    (h : AbstractChainState.Inv (CertP pcall ex) (CertPL ex) (CertPC ex) n) :
    AbstractChainState.Inv (CertP pcall ex') (CertPL ex') (CertPC ex') n :=
  inv_mono (fun _ => certP_mono hg) (fun _ => certPL_mono hg)
    (fun _ => certPC_mono hg) h

theorem certP_of_checkAny {P1 : Type} {pcall : AbstractChain.PrivateCall P1}
    {S : AbstractChain.State P1} (hsec : AbstractChain.CheckAnySecure pcall S)
    {c : ValueCertificate} {v : ViewValue}
    (h : pcall.checkAny S.extra.priv c = some v) :
    CertP pcall S.extra (c, v) :=
  ⟨h, (hsec.1 c v h).1, (hsec.1 c v h).2⟩

theorem contextLearns_of_query {M CS P1 : Type}
    (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (pcall : AbstractChain.PrivateCall P1) (S : AbstractChain.State P1)
    (id : NodeID) (evt : Event) (q : Query) (ctx : ReplicatedLogServiceAPI.Context)
    (nc : AbstractChain.Node) (hn : HonestNode S.nodes id nc)
    (hq : AbstractChain.QueryValid pcall S id evt q.first.first) :
    AbstractChainState.ContextLearns (CertP pcall S.extra) (CertPL S.extra)
      (CertPC S.extra)
      (HotStuffLogServiceImplementation.context wf codec evt q ctx).first.second := by
  obtain ⟨hnode, hchk, hent, ⟨hhq, -⟩, hsec, hes⟩ := hq
  obtain ⟨hcom, hprep, hpre, _, hvc, hprop, -⟩ := hnode nc hn
  constructor
  ·
    intro cv h
    simp only [HotStuffLogServiceImplementation.context,
      HotStuffLogServiceImplementation.readings, Option.bind_eq_some_iff] at h
    obtain ⟨⟨w, b, qc⟩, h1, h2⟩ := h
    have := hprop _ w b qc h1
    obtain ⟨_, _, _, _, _, _, hm⟩ := this
    subst h2
    obtain ⟨c, v⟩ := cv
    exact certP_of_checkAny hsec hm.2
  ·
    intro c h
    simp only [HotStuffLogServiceImplementation.context,
      HotStuffLogServiceImplementation.readings] at h
    obtain ⟨w, cc, val⟩ := c
    obtain ⟨_, _, hc, _⟩ := (hprep _).2 w cc val h
    exact certP_of_checkAny hsec (hsec.2.1 _ _ hc)
  ·
    intro c h
    simp only [HotStuffLogServiceImplementation.context,
      HotStuffLogServiceImplementation.readings] at h
    obtain ⟨w, cc, val⟩ := c
    obtain ⟨_, hv, hc, hmaj, _⟩ := (hpre _).2 w cc val h
    refine ⟨certP_of_checkAny hsec (hsec.2.2.1 _ _ hc).1, Or.inl ?_⟩
    show S.extra.precommitted cc.view = true
    rw [hv]; exact hmaj
  ·
    intro c h
    simp only [HotStuffLogServiceImplementation.context,
      HotStuffLogServiceImplementation.readings] at h
    obtain ⟨w, cc, val⟩ := c
    obtain ⟨_, hv, hc, hcm, _⟩ := (hcom _).2 w cc val h
    have hcm' : S.extra.committed cc.view = true := by rw [hv]; exact hcm
    exact ⟨certP_of_checkAny hsec (hsec.2.2.2 _ _ hc).1, Or.inr hcm', hcm'⟩
  ·
    intro cv h
    simp only [HotStuffLogServiceImplementation.context,
      HotStuffLogServiceImplementation.readings] at h
    unfold HotStuffLogServiceImplementation.enteredPayload at h
    split at h
    · cases h
    · rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨w, p, pl⟩, h1, h2⟩ := h
      obtain ⟨_, _, hpl⟩ := (hvc _).2 w p pl h1
      obtain ⟨heq, hsome⟩ := hhq w p
      subst h2
      obtain ⟨c, v⟩ := cv
      refine certP_of_checkAny hsec ((hsome ?_).2.2 c v ?_)
      · rw [heq, hpl]; rfl
      · rw [heq, hpl]
    · split at h
      · split_ifs at h
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨x, h1, h2⟩ := h
        simp only [id_eq] at h2
        subst h2
        obtain ⟨c, v⟩ := cv
        refine certP_of_checkAny hsec (((hhq _ _).2 ?_).2.2 c v h1)
        rw [h1]; rfl
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨val, h1, h2⟩ := h
        subst h2
        rw [hchk _] at h1
        exact certP_of_checkAny hsec h1
      · cases h
    · cases h
  ·
    intro c val h
    simp only [HotStuffLogServiceImplementation.context] at h
    rw [hchk c] at h
    exact certP_of_checkAny hsec h
  ·
    intro c val h
    simp only [HotStuffLogServiceImplementation.context,
      HotStuffLogServiceImplementation.commitCheck] at h
    split at h
    · rename_i he
      rw [hchk c] at h
      have he' : pcall.checkEntry S.extra.priv (c.view + 1)
          (HotStuffBlock.entryCommit c) = true := by
        rw [← hent]; exact he
      have hj := hes.1 _ _ he'
      unfold AbstractChain.EntryJustified at hj
      rw [HotStuffBlock.decodeEntry_entryCommit] at hj
      have hcm : S.extra.committed c.view = true := by simpa using hj.2.2
      exact ⟨certP_of_checkAny hsec h, Or.inr hcm, hcm⟩
    · cases h

def LStep {NN : Type} (l' l : EnumeratedNetwork.LocalTransition NN) : Prop :=
  l' = l ∨ (l' = .interrupt ∧ ∃ cr src msg presigs, l = .message cr src msg presigs)

theorem LStep.trans {NN : Type} {a b c : EnumeratedNetwork.LocalTransition NN}
    (h1 : LStep a b) (h2 : LStep b c) : LStep a c := by
  rcases h1 with rfl | ⟨rfl, cr, s, m, p, rfl⟩
  · exact h2
  · rcases h2 with h | ⟨h, _⟩
    · exact Or.inr ⟨rfl, cr, s, m, p, h.symm⟩
    · cases h

theorem LStep.not_timeout {NN : Type} {l' l : EnumeratedNetwork.LocalTransition NN}
    (h : LStep l' l) (hl : ∀ t, l ≠ .timeout t) : ∀ t, l' ≠ .timeout t := by
  rcases h with rfl | ⟨rfl, _⟩
  · exact hl
  · intro t ht; cases ht

theorem lockstep1_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : NodeID)
    (X : JoinProgram2Sum.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ l', AbstractProtocol2Sum.lockstep1 codec (.local_ d X l) =
      .local_ d X.first l' ∧ LStep l' l := by
  cases l with
  | interrupt => exact ⟨_, rfl, Or.inl rfl⟩
  | timeout t => exact ⟨_, rfl, Or.inl rfl⟩
  | message created src msg presigs =>
    simp only [AbstractProtocol2Sum.lockstep1]
    split
    · exact ⟨_, rfl, Or.inl rfl⟩
    · exact ⟨_, rfl, Or.inr ⟨rfl, _, _, _, _, rfl⟩⟩

theorem lockstep2_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : NodeID)
    (X : JoinProgram2Sum.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ l', AbstractProtocol2Sum.lockstep2 codec (.local_ d X l) =
      .local_ d X.second l' ∧ LStep l' l := by
  cases l with
  | interrupt => exact ⟨_, rfl, Or.inl rfl⟩
  | timeout t => exact ⟨_, rfl, Or.inl rfl⟩
  | message created src msg presigs =>
    simp only [AbstractProtocol2Sum.lockstep2]
    split
    · exact ⟨_, rfl, Or.inl rfl⟩
    · exact ⟨_, rfl, Or.inr ⟨rfl, _, _, _, _, rfl⟩⟩

theorem transition1_ctx {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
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
    ∃ C l0, tr.base = .local_ d C l0 ∧ c = C.first ∧ LStep l l0 := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d', C, l0⟩
  · simp [AbstractProtocol2Sum.transition1,
      AbstractProtocol2Sum.wrapTransition, AbstractProtocol2Sum.lockstep1] at h
  · simp only [AbstractProtocol2Sum.transition1,
      AbstractProtocol2Sum.wrapTransition] at h
    split_ifs at h with hc
    · obtain ⟨l', e, hl⟩ := lockstep1_local codec d' C l0
      rw [e] at h
      cases h
      exact ⟨C, l0, rfl, rfl, hl⟩
    · obtain ⟨l', e, _⟩ := lockstep1_local codec d' ctx0 l0
      rw [e] at h
      cases h
      exact absurd ⟨HonestNode.lt hn, HonestNode.isSome hn⟩ hc

theorem transition2_ctx {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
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
    ∃ C l0, tr.base = .local_ d C l0 ∧ c = C.second ∧ LStep l l0 := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d', C, l0⟩
  · simp [AbstractProtocol2Sum.transition2,
      AbstractProtocol2Sum.wrapTransition, AbstractProtocol2Sum.lockstep2] at h
  · simp only [AbstractProtocol2Sum.transition2,
      AbstractProtocol2Sum.wrapTransition] at h
    split_ifs at h with hc
    · obtain ⟨l', e, hl⟩ := lockstep2_local codec d' C l0
      rw [e] at h
      cases h
      exact ⟨C, l0, rfl, rfl, hl⟩
    · obtain ⟨l', e, _⟩ := lockstep2_local codec d' ctx0 l0
      rw [e] at h
      cases h
      exact absurd ⟨HonestNode.lt hn, HonestNode.isSome hn⟩ hc

theorem rTr_ctx {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (q : Query) {d : NodeID} {C : Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : (rTr (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      wf crypto codec tr (some q)).base = .local_ d C l) :
    ∃ trctx, tr.base = .local_ d trctx l ∧
      C = HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d', trctx, l0⟩
  · simp [rTr, ProofBuilder.restrictTransition] at h
  · simp only [rTr, ProofBuilder.restrictTransition] at h
    cases h
    exact ⟨trctx, rfl, rfl⟩

theorem csInv_next {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {id : NodeID} {node' : Node}
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id node') :
    let ch' := (nextState wf pcall0 crypto codec st tr qy).extra.first.first
    AbstractChainState.Inv (CertP (chainPC pcall0 codec) ch') (CertPL ch')
      (CertPC ch') node'.first.second := by
  intro ch'
  have hg := chainGrows_next wf pcall0 crypto codec st tr qy
  obtain ⟨n, hn, hcase⟩ := next_honest_cases _ _ _ st _ hn'
  have hpre := (hinv.2.2.2 id n hn).1
  rcases hcase with e | ⟨_, e⟩
  · subst e; exact csInv_grow hg hpre
  · subst e
    refine csInv_grow hg ?_
    refine (AbstractChainState.nextNode_inv _ crypto _ _ id n.first.second hpre
      ?_).1
    intro dest ctx l hb hid
    subst hid
    obtain ⟨C1, l1, hb1, hc1, -⟩ := transition2_ctx _ _ _ _ hb (honest_nodes1 hn)
    obtain ⟨C, l0, hb0, hc0, -⟩ := transition1_ctx _ _ _ _ hb1 hn
    have hloc : ∃ trctx l', tr.base = .local_ id trctx l' := by
      rcases htb : tr.base with ⟨g⟩ | ⟨d', trctx, l'⟩
      · simp [rTr, ProofBuilder.restrictTransition, htb] at hb0
      · simp only [rTr, ProofBuilder.restrictTransition, htb] at hb0
        cases hb0
        exact ⟨_, _, rfl⟩
    obtain ⟨trctx, l', htb⟩ := hloc
    obtain ⟨q, rfl⟩ : ∃ q, qy = some q := by
      have := hqv.1.1 (by rw [htb]; exact ⟨HonestNode.lt hn, HonestNode.isSome hn⟩)
      exact Option.isSome_iff_exists.1 this
    have hQ := hqv.2 q rfl
    rw [htb] at hQ
    obtain ⟨trctx', htb', hC⟩ := rTr_ctx wf crypto codec tr q hb0
    rw [hc1, hc0, hC]
    have hchq : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) id
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.first := by
      rw [htb]; exact hQ.1.1
    exact contextLearns_of_query wf codec (chainPC pcall0 codec) (chainSt st) id
      _ q trctx' n.first.first (honest_nodes1 (honest_nodes1 hn)) hchq

theorem applyContext_locked (n : AbstractChainState.Node)
    (ctx : ChainStateAPI.Context) :
    AbstractChainState.QCLe n.lockedQC (AbstractChainState.applyContext n ctx).lockedQC ∧
    ∀ x, ctx.precommitted () = some x →
      AbstractChainState.QCLe (some x.2)
        (AbstractChainState.applyContext n ctx).lockedQC := by
  have hq : ∀ m cv, (AbstractChainState.learnQC m cv).lockedQC = m.lockedQC := by
    intro m cv; rw [AbstractChainState.learnQC_eq]
    cases HotStuffBlock.blockOfValue cv.2 <;> rfl
  have hl : ∀ m cv, AbstractChainState.QCLe m.lockedQC
        (AbstractChainState.learnLock m cv).lockedQC ∧
      AbstractChainState.QCLe (some cv) (AbstractChainState.learnLock m cv).lockedQC := by
    intro m cv; rw [AbstractChainState.learnLock_eq]
    exact (AbstractChainState.raise_spec _ _).2
  have hc : ∀ m cv, (AbstractChainState.learnCommit m cv).lockedQC = m.lockedQC := by
    intro m cv; rw [AbstractChainState.learnCommit_eq]
  have he : ∀ m wp, (AbstractChainState.enter m wp).lockedQC = m.lockedQC := by
    intro m wp; unfold AbstractChainState.enter; split_ifs <;> rfl
  have hopt : ∀ {α : Type} (f : AbstractChainState.Node → α → AbstractChainState.Node),
      (∀ m a, AbstractChainState.QCLe m.lockedQC (f m a).lockedQC) →
      ∀ m o, AbstractChainState.QCLe m.lockedQC
        (AbstractChainState.applyOpt f m o).lockedQC := by
    intro α f hf m o
    cases o with
    | none => exact AbstractChainState.QCLe.refl _
    | some a => exact hf m a
  have mq : ∀ m cv, AbstractChainState.QCLe m.lockedQC
      (AbstractChainState.learnQC m cv).lockedQC := by
    intro m cv; rw [hq]; exact AbstractChainState.QCLe.refl _
  have mp : ∀ m (c : View × AbstractChainState.QC), AbstractChainState.QCLe m.lockedQC
      (AbstractChainState.applyPrepared m c).lockedQC := fun m c => mq m c.2
  have mpc : ∀ m (c : View × AbstractChainState.QC), AbstractChainState.QCLe m.lockedQC
      (AbstractChainState.applyPrecommitted m c).lockedQC := by
    intro m c; unfold AbstractChainState.applyPrecommitted
    exact (mq _ _).trans (hl _ _).1
  have mc : ∀ m (c : View × AbstractChainState.QC), AbstractChainState.QCLe m.lockedQC
      (AbstractChainState.applyCommitted m c).lockedQC := by
    intro m c; unfold AbstractChainState.applyCommitted; rw [hc]
    exact (mq _ _).trans (hl _ _).1
  have me : ∀ m (wp : View × ViewProof), AbstractChainState.QCLe m.lockedQC
      (AbstractChainState.enter m wp).lockedQC := by
    intro m wp; rw [he]; exact AbstractChainState.QCLe.refl _
  unfold AbstractChainState.applyContext
  refine ⟨?_, ?_⟩
  · exact (hopt _ mq _ _).trans ((hopt _ mp _ _).trans ((hopt _ mpc _ _).trans
      ((hopt _ mc _ _).trans ((hopt _ mq _ _).trans (hopt _ me _ _)))))
  · intro x hx
    rw [hx]
    exact ((hl _ x.2).2).trans ((hopt _ mc _ _).trans ((hopt _ mq _ _).trans
      (hopt _ me _ _)))

theorem applyOptLearned_lockedQC (m : AbstractChainState.Node)
    (o : Option (View × AbstractChainState.QC)) :
    (AbstractChainState.applyOpt AbstractChainState.applyLearned m o).lockedQC =
      m.lockedQC := by
  cases o with
  | none => rfl
  | some c =>
    show (AbstractChainState.applyLearned m c).lockedQC = m.lockedQC
    unfold AbstractChainState.applyLearned
    rw [AbstractChainState.learnCommit_eq, AbstractChainState.learnQC_eq]
    cases HotStuffBlock.blockOfValue c.2.2 <;> rfl

theorem applyOptCommitted_locked (m : AbstractChainState.Node)
    (o : Option (View × AbstractChainState.QC)) :
    AbstractChainState.QCLe m.lockedQC
      (AbstractChainState.applyOpt AbstractChainState.applyLearned m o).lockedQC := by
  rw [applyOptLearned_lockedQC]; exact AbstractChainState.QCLe.refl _

theorem enteredStage_lockedQC (b : Bool) (m : AbstractChainState.Node)
    (o : Option (View × AbstractChainState.QC)) :
    (if b = true then m
       else AbstractChainState.applyOpt AbstractChainState.applyLearned m o).lockedQC =
      m.lockedQC := by
  split
  · rfl
  · exact applyOptLearned_lockedQC _ _

theorem enteredStage_locked (b : Bool) (m : AbstractChainState.Node)
    (o : Option (View × AbstractChainState.QC)) :
    AbstractChainState.QCLe m.lockedQC
      (if b = true then m
       else AbstractChainState.applyOpt AbstractChainState.applyLearned m o).lockedQC := by
  rw [enteredStage_lockedQC]; exact AbstractChainState.QCLe.refl _

theorem fetchedNode_lockedQC (d : Time) (n : AbstractChainState.Node) (t : Time) :
    (AbstractChainState.fetchedNode d n t).lockedQC = n.lockedQC := by
  unfold AbstractChainState.fetchedNode; split <;> rfl

theorem retarget_lockedQC (n : AbstractChainState.Node) :
    (AbstractChainState.retarget n).lockedQC = n.lockedQC :=
  AbstractChainState.retarget_pres (fun m => m.lockedQC) (fun _ _ _ => rfl) n

theorem cs_nextNode_locked {P2 Nonce : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P2)
    (T : AbstractChainState.Transition P2 Nonce) (id : NodeID)
    (nd : AbstractChainState.Node) :
    AbstractChainState.QCLe nd.lockedQC
      (AbstractChainState.nextNode pcall crypto S T id nd).lockedQC ∧
    ∀ ctx l, T.base = .local_ id ctx l → (∀ t, l ≠ .timeout t) →
      ∀ x, ctx.precommitted () = some x →
        AbstractChainState.QCLe (some x.2)
          (AbstractChainState.nextNode pcall crypto S T id nd).lockedQC := by
  have hq : ∀ m o, (AbstractChainState.applyOpt AbstractChainState.learnQC m o).lockedQC =
      m.lockedQC := by
    intro m o; cases o with
    | none => rfl
    | some cv => rw [AbstractChainState.applyOpt, AbstractChainState.learnQC_eq]
                 cases HotStuffBlock.blockOfValue cv.2 <;> rfl
  rcases T with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d, c, l⟩
  · exact ⟨AbstractChainState.QCLe.refl _, fun ctx l h => by cases h⟩
  · by_cases hid : id = d
    · subst hid
      have e : AbstractChainState.nextNode pcall crypto S ⟨.local_ id c l, abs⟩ id nd =
          AbstractChainState.nextNodeLocal pcall crypto S ⟨.local_ id c l, abs⟩ nd := by
        simp [AbstractChainState.nextNode]
      rw [e]
      unfold AbstractChainState.nextNodeLocal
      cases l with
      | timeout t =>
        refine ⟨?_, fun ctx l' h hl => by cases h; exact absurd rfl (hl t)⟩
        dsimp only
        split_ifs <;> (try split) <;>
          first
          | exact AbstractChainState.QCLe.refl _
          | exact (applyContext_locked nd c).1
          | (simp only [fetchedNode_lockedQC]; exact (applyContext_locked nd c).1)
          | (simp only [AbstractChainState.timeoutNode, retarget_lockedQC,
              fetchedNode_lockedQC]; exact (applyContext_locked nd c).1)
      | interrupt =>
        dsimp only
        simp only [← apply_ite AbstractChainState.retarget, retarget_lockedQC]
        refine ⟨((show AbstractChainState.QCLe _ _ by
            rw [hq]; exact (applyContext_locked nd c).1)).trans
            (applyOptCommitted_locked _ _) |>.trans (enteredStage_locked _ _ _), fun ctx l' h _ x hx => ?_⟩
        cases h
        exact ((show AbstractChainState.QCLe _ _ by
            rw [hq]; exact (applyContext_locked nd _).2 x hx)).trans
            (applyOptCommitted_locked _ _) |>.trans (enteredStage_locked _ _ _)
      | message cr src msg presigs =>
        dsimp only
        simp only [← apply_ite AbstractChainState.retarget, retarget_lockedQC]
        refine ⟨((show AbstractChainState.QCLe _ _ by
            rw [hq]; exact (applyContext_locked nd c).1)).trans
            (applyOptCommitted_locked _ _) |>.trans (enteredStage_locked _ _ _), fun ctx l' h _ x hx => ?_⟩
        cases h
        exact ((show AbstractChainState.QCLe _ _ by
            rw [hq]; exact (applyContext_locked nd _).2 x hx)).trans
            (applyOptCommitted_locked _ _) |>.trans (enteredStage_locked _ _ _)
    · have e : AbstractChainState.nextNode pcall crypto S ⟨.local_ d c l, abs⟩ id nd = nd := by
        simp [AbstractChainState.nextNode, hid]
      rw [e]
      refine ⟨AbstractChainState.QCLe.refl _, fun ctx l' h => ?_⟩
      cases h; exact absurd rfl hid

theorem chain_locked_cases {P1 Nonce : Type} (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State P1)
    (T : AbstractChain.Transition P1 Nonce) (id : NodeID)
    (nd : AbstractChain.Node) (w : View) (qc : AbstractChain.QC)
    (h : ((AbstractChain.nextNode pcall crypto S T id nd).views w).locked = some qc) :
    (nd.views w).locked = some qc ∨
    ∃ cctx l, T.base = .local_ id cctx l ∧
      AbstractChain.PrecommitStep pcall S.extra cctx.toReads (nd.views w) id
        (EnumeratedNetwork.transitionEvent crypto T.base) w := by
  rcases T with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d, c, l⟩
  · exact Or.inl h
  · by_cases hid : id = d ∧ id < S.nodes.length
    · obtain ⟨rfl, _⟩ := hid
      by_cases hp : AbstractChain.PrecommitStep pcall S.extra c.toReads (nd.views w) id
          (EnumeratedNetwork.transitionEvent crypto (.local_ id c l)) w
      · exact Or.inr ⟨c, l, rfl, hp⟩
      · left
        simp only [AbstractChain.nextNode, AbstractChain.nextNodeLocal,
          AbstractChain.nextViewNode, and_self, *, ite_true, false_and,
          ite_false] at h
        exact h
    · simp only [AbstractChain.nextNode, hid, ite_false] at h
      exact Or.inl h

end InvarChain

end HotStuffLogServiceRestriction
