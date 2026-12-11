import Lib4.ReplicatedLogService.CoreView.State

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
set_option linter.deprecated false

namespace CoreView

variable {Private Nonce : Type}

theorem tr2_local (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (crypto : Cryptosystem Nonce)
    (st : JState Private) (dest : NodeID) (cctx : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition)
    (qy : Option (JoinProgram2Sum.X2 LMQuery CRQuery)) :
    ∃ c2, (AbstractProtocol2Sum.transition2 codec
        (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 st
        { base := ProofBuilder.restrictTransition ctxFn crypto codec
            (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy (.local_ dest cctx l),
          abs := abs }).base = .local_ dest c2 (l2Of codec l) ∧
      (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true → ∀ q, qy = some q →
        c2 = (ctxFn codec (EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l))
          q cctx).second) := by
  simp only [AbstractProtocol2Sum.transition2, ProofBuilder.restrictTransition,
    AbstractProtocol2Sum.wrapTransition]
  by_cases hl : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  · simp only [hl, and_self, ↓reduceIte, lockstep2_local]
    refine ⟨_, rfl, fun _ q hq => ?_⟩
    subst hq; rfl
  · simp only [hl, ↓reduceIte, lockstep2_local]
    exact ⟨_, rfl, fun h => h.elim⟩

theorem nodes2_get! (st : JState Private) (i : NodeID) (n : JoinProgram2Sum.X2 LMNode CRNode)
    (hn : HonestNode st.nodes i n) :
    ((AbstractProtocol2Sum.state2 st).nodes[i]!).get! = n.second :=
  get!_of_honest (honest_state2 hn)

theorem suspectFairM_of (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private)
    (tr : AbstractNetwork.Transition CoreAPI.Context Nonce
      (JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
        AbstractCoreReq.ExtraTransition))
    (qy : Option (JoinProgram2Sum.X2 LMQuery CRQuery))
    (hqv : ProofBuilder.QueryValidity crypto codec (qokE pc crypto codec) st tr.base qy)
    (id : NodeID) (key : CoreAPI.Key) (epoch : Nat)
    (hc : ProofBuilder.Fair (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Tickp
      ((LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Fair crypto codec pc)
      (.extraF (.second (.suspectF id key epoch))) st
      { base := ProofBuilder.restrictTransition ctxFn crypto codec
          (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy tr.base,
        abs := tr.abs }) :
    CRFairM (apcall pc codec) crypto (.suspectF id key epoch) (astOf codec st)
      { base := tr.base, abs := reftr crypto codec st tr qy } := by
  intro hse
  obtain ⟨m, hm, hep, hsu, hk, hctx, hst⟩ := hse
  obtain ⟨n, hn, rfl⟩ := ast_honest_inv codec st id m hm
  obtain ⟨base, abs⟩ := tr
  have hidl := live_of_honest hn
  cases base with
  | global g =>
    have := hc ⟨n.second, honest_state2 hn, hep, hsu, hk, trivial, hst⟩
    simp only [AbstractProtocol2Sum.transition2, ProofBuilder.restrictTransition,
      AbstractProtocol2Sum.wrapTransition, AbstractProtocol2Sum.lockstep2] at this
  | local_ dest cctx l =>
    obtain ⟨c2, hb, hc2⟩ := tr2_local codec crypto st dest cctx l abs qy
    have hse2 : AbstractCoreReq.SuspectEnabled (AbstractProtocol2Sum.state2 st)
        (AbstractProtocol2Sum.transition2 codec
          (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 st
          { base := ProofBuilder.restrictTransition ctxFn crypto codec
              (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy
              (.local_ dest cctx l), abs := abs }) id key epoch := by
      refine ⟨n.second, honest_state2 hn, hep, hsu, hk, ?_, hst⟩
      rw [hb]
      intro hd
      subst hd
      obtain ⟨q, rfl⟩ : ∃ q, qy = some q := Option.isSome_iff_exists.1 (hqv.1.1 hidl)
      rw [hc2 hidl q rfl]
      exact hctx rfl
    have := hc hse2
    erw [hb] at this
    cases l with
    | timeout t =>
      simp only [l2Of] at this
      obtain ⟨h1, h2, h3⟩ := this
      refine ⟨h1, h2, ?_⟩
      subst h1
      rw [ast_get! codec st dest n hn, suspect_mk]
      rw [nodes2_get! st dest n hn] at h3
      have hlen : (AbstractProtocol2Sum.state2 st).nodes.length = (astOf codec st).nodes.length := by
        rw [state2_nodes_length, astOf_nodes_length]
      rw [hlen] at h3
      by_cases hl : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
      · obtain ⟨q, rfl⟩ : ∃ q, qy = some q := Option.isSome_iff_exists.1 (hqv.1.1 hl)
        rw [hc2 hl q rfl] at h3
        exact h3
      · exact absurd hidl hl
    | interrupt => simp only [l2Of] at this
    | message created src msg presigs =>
      rcases hdec : codec.dec msg with _ | (m | m) <;> simp only [l2Of, hdec] at this

theorem gossipFairM_of (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private)
    (tr : AbstractNetwork.Transition CoreAPI.Context Nonce
      (JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
        AbstractCoreReq.ExtraTransition))
    (qy : Option (JoinProgram2Sum.X2 LMQuery CRQuery))
    (hqv : ProofBuilder.QueryValidity crypto codec (qokE pc crypto codec) st tr.base qy)
    (src dest' : NodeID) (epoch : Nat)
    (hc : ProofBuilder.Fair (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Tickp
      ((LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Fair crypto codec pc)
      (.extraF (.second (.gossipF src dest' epoch))) st
      { base := ProofBuilder.restrictTransition ctxFn crypto codec
          (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy tr.base,
        abs := tr.abs }) :
    CRFairM (apcall pc codec) crypto (.gossipF src dest' epoch) (astOf codec st)
      { base := tr.base, abs := reftr crypto codec st tr qy } := by
  intro hge
  obtain ⟨sm, dm, hsm, hdm, hep, hlt, hheld, hctx, hst⟩ := hge
  obtain ⟨sn, hsn, rfl⟩ := ast_honest_inv codec st src sm hsm
  obtain ⟨dn, hdn, rfl⟩ := ast_honest_inv codec st dest' dm hdm
  obtain ⟨base, abs⟩ := tr
  have hidl := live_of_honest hdn
  cases base with
  | global g =>
    have := hc ⟨sn.second, dn.second, honest_state2 hsn, honest_state2 hdn, hep, hlt, hheld,
      trivial, hst⟩
    simp only [AbstractProtocol2Sum.transition2, ProofBuilder.restrictTransition,
      AbstractProtocol2Sum.wrapTransition, AbstractProtocol2Sum.lockstep2] at this
  | local_ dest cctx l =>
    obtain ⟨c2, hb, hc2⟩ := tr2_local codec crypto st dest cctx l abs qy
    have hge2 : AbstractCoreReq.GossipEnabled (AbstractProtocol2Sum.state2 st)
        (AbstractProtocol2Sum.transition2 codec
          (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 st
          { base := ProofBuilder.restrictTransition ctxFn crypto codec
              (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy
              (.local_ dest cctx l), abs := abs }) src dest' epoch := by
      refine ⟨sn.second, dn.second, honest_state2 hsn, honest_state2 hdn, hep, hlt, hheld, ?_, hst⟩
      rw [hb]
      intro hd
      subst hd
      obtain ⟨q, rfl⟩ : ∃ q, qy = some q := Option.isSome_iff_exists.1 (hqv.1.1 hidl)
      rw [hc2 hidl q rfl]
      exact hctx rfl
    have := hc hge2
    erw [hb] at this
    cases l with
    | timeout t => simp only [l2Of] at this
    | interrupt => simp only [l2Of] at this
    | message created src' msg presigs =>
      rcases hdec : codec.dec msg with _ | (m | m) <;> simp only [l2Of, hdec] at this
      obtain ⟨h1, h2⟩ := this
      have hidl' : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
        rw [h1]; exact hidl
      obtain ⟨q, rfl⟩ : ∃ q, qy = some q := Option.isSome_iff_exists.1 (hqv.1.1 hidl')
      have hc2' := hc2 hidl' q rfl
      rw [nodes2_get! st dest' dn hdn] at h2
      refine ⟨h1, ?_⟩
      rw [ast_get! codec st dest' dn hdn]
      obtain ⟨h2, h3⟩ := h2
      refine ⟨?_, ?_⟩
      · simp only [AbstractCoreReq.LearnOk] at h2
        erw [hb] at h2
        simp only [EnumeratedNetwork.transitionEvent] at h2 ⊢
        rw [hc2'] at h2
        exact h2
      · exact h3

theorem crFairM_of (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private)
    (tr : AbstractNetwork.Transition CoreAPI.Context Nonce
      (JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
        AbstractCoreReq.ExtraTransition))
    (qy : Option (JoinProgram2Sum.X2 LMQuery CRQuery))
    (hqv : ProofBuilder.QueryValidity crypto codec (qokE pc crypto codec) st tr.base qy)
    (t : AbstractCoreReq.Task)
    (hc : ProofBuilder.Fair (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Tickp
      ((LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Fair crypto codec pc)
      (.extraF (.second t)) st
      { base := ProofBuilder.restrictTransition ctxFn crypto codec
          (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy tr.base,
        abs := tr.abs }) :
    CRFairM (apcall pc codec) crypto t (astOf codec st)
      { base := tr.base, abs := reftr crypto codec st tr qy } := by
  cases t with
  | suspectF id key epoch => exact suspectFairM_of pc crypto codec st tr qy hqv id key epoch hc
  | gossipF src dest epoch => exact gossipFairM_of pc crypto codec st tr qy hqv src dest epoch hc

theorem tr1_local (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (crypto : Cryptosystem Nonce)
    (st : JState Private) (dest : NodeID) (cctx : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition)
    (qy : Option (JoinProgram2Sum.X2 LMQuery CRQuery)) :
    ∃ c1, (AbstractProtocol2Sum.transition1 codec
        (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 st
        { base := ProofBuilder.restrictTransition ctxFn crypto codec
            (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy (.local_ dest cctx l),
          abs := abs }).base = .local_ dest c1 (l1Of codec l) ∧
      (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true → ∀ q, qy = some q →
        c1 = (ctxFn codec (EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l))
          q cctx).first) := by
  simp only [AbstractProtocol2Sum.transition1, ProofBuilder.restrictTransition,
    AbstractProtocol2Sum.wrapTransition]
  by_cases hl : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  · simp only [hl, and_self, ↓reduceIte, lockstep1_local]
    refine ⟨_, rfl, fun _ q hq => ?_⟩
    subst hq; rfl
  · simp only [hl, ↓reduceIte, lockstep1_local]
    exact ⟨_, rfl, fun h => h.elim⟩

theorem hbFairM_of (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private)
    (tr : AbstractNetwork.Transition CoreAPI.Context Nonce
      (JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
        AbstractCoreReq.ExtraTransition))
    (qy : Option (JoinProgram2Sum.X2 LMQuery CRQuery))
    (hinv : Invar crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec (qokE pc crypto codec) st tr.base qy)
    (h : NodeID)
    (hc : ProofBuilder.Fair (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Tickp
      ((LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Fair crypto codec pc)
      (.extraF (.first (.heartbeatF h))) st
      { base := ProofBuilder.restrictTransition ctxFn crypto codec
          (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy tr.base,
        abs := tr.abs }) :
    HeartbeatFair (apcall pc codec) crypto h (astOf codec st)
      { base := tr.base, abs := reftr crypto codec st tr qy } := by
  intro hen
  obtain ⟨m, hm, hheld, hst⟩ := hen
  obtain ⟨n, hn, rfl⟩ := ast_honest_inv codec st h m hm
  have hheld' : n.second.held.size > 0 := hheld
  obtain ⟨-, -, hx1, -, -⟩ := hinv
  have haw : n.first.awake = true := by
    obtain ⟨he, hi⟩ := hx1 h n hn
    cases hcw : n.second.awake
    · exfalso
      have e := congrArg AbstractCoreReq.Node.held (hi hcw).2
      simp only [AbstractCoreReq.initNode] at e
      rw [e] at hheld'
      exact absurd hheld' (by decide)
    · rw [he, hcw]
  obtain ⟨base, abs⟩ := tr
  have hidl := live_of_honest hn
  cases base with
  | global g =>
    have := hc ⟨n.first, honest_state1 hn, haw, trivial, hst⟩
    simp only [AbstractProtocol2Sum.transition1, ProofBuilder.restrictTransition,
      AbstractProtocol2Sum.wrapTransition, AbstractProtocol2Sum.lockstep1] at this
  | local_ dest cctx l =>
    obtain ⟨c1, hb, hc1⟩ := tr1_local codec crypto st dest cctx l abs qy
    have hen1 : AbstractLogManager.HeartbeatEnabled (AbstractProtocol2Sum.state1 st)
        (AbstractProtocol2Sum.transition1 codec
          (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 st
          { base := ProofBuilder.restrictTransition ctxFn crypto codec
              (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy
              (.local_ dest cctx l), abs := abs }) h := by
      refine ⟨n.first, honest_state1 hn, haw, ?_, hst⟩
      rw [hb]
      intro hd
      subst hd
      obtain ⟨q, rfl⟩ : ∃ q, qy = some q := Option.isSome_iff_exists.1 (hqv.1.1 hidl)
      rw [hc1 hidl q rfl]
      obtain ⟨e, hre, hq⟩ := hqv.2 q rfl
      simp only [LogServiceJoin.coreSpec, AbstractProtocol2Sum.spec, AbstractProtocol2Sum.QueryOk,
        AbstractLogManager.spec, AbstractCoreReq.spec, ProofBuilder.Vertex.build] at hq
      have cf := (crFacts_of (honest_state2 hn) hq.2).rel hre
      show q.second.holding () = true
      rw [cf.holding]
      exact decide_eq_true hheld'
    have := hc hen1
    erw [hb] at this
    revert this
    simp only []
    generalize he1 : EnumeratedNetwork.transitionEvent crypto
      (.local_ dest c1 (l1Of codec l) : EnumeratedNetwork.Transition LogManagerAPI.Context Nonce) = e1
    cases e1 with
    | message msg sigs =>
      rintro ⟨hd, b, hf⟩
      obtain ⟨-, hev⟩ := l1Of_event crypto codec dest c1 cctx l msg sigs he1
      show match (EnumeratedNetwork.Transition.local_ dest cctx l : EnumeratedNetwork.Transition
          CoreAPI.Context Nonce), EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ dest cctx l) with
        | .local_ d _ _, .message msg _ => d = h ∧ ∃ b, (apcall pc codec).fetch msg = some (h, b)
        | _, _ => False
      rw [hev]
      exact ⟨hd, b, hf⟩
    | _ => simp

theorem syncFairM_of (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private)
    (tr : AbstractNetwork.Transition CoreAPI.Context Nonce
      (JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
        AbstractCoreReq.ExtraTransition))
    (qy : Option (JoinProgram2Sum.X2 LMQuery CRQuery))
    (hinv : Invar crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec (qokE pc crypto codec) st tr.base qy)
    (x : NodeID) (num : SeqNum)
    (hc : ProofBuilder.Fair (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Tickp
      ((LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Fair crypto codec pc)
      (.extraF (.first (.syncF x num))) st
      { base := ProofBuilder.restrictTransition ctxFn crypto codec
          (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy tr.base,
        abs := tr.abs }) :
    SyncFairM (apcall pc codec) crypto codec x num (astOf codec st)
      { base := tr.base, abs := reftr crypto codec st tr qy } := by
  intro hen
  obtain ⟨m, hm, hheld, hexe, hrec, hstab, hf, hctx⟩ := hen
  obtain ⟨n, hn, rfl⟩ := ast_honest_inv codec st x m hm
  have hheld' : n.second.held.size > 0 := hheld
  have hx1 := hinv.2.2.1
  have haw : n.first.awake = true := by
    obtain ⟨he, hi⟩ := hx1 x n hn
    cases hcw : n.second.awake
    · exfalso
      have e := congrArg AbstractCoreReq.Node.held (hi hcw).2
      simp only [AbstractCoreReq.initNode] at e
      rw [e] at hheld'
      exact absurd hheld' (by decide)
    · rw [he, hcw]
  have hrec1 : AbstractLogManager.RecordedL (AbstractProtocol2Sum.state1 st) num := by
    obtain ⟨h, hn', hhn, hs⟩ := hrec
    obtain ⟨n2, hn2, rfl⟩ := ast_honest_inv codec st h hn' hhn
    exact ⟨h, n2.first, honest_state1 hn2, hs⟩
  have hidl := live_of_honest hn
  have hnext : ∀ (S : AbstractLogManager.State Private) (T : AbstractLogManager.Transition Private Nonce),
      S = AbstractProtocol2Sum.state1 st →
      T = AbstractProtocol2Sum.transition1 codec
        (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 st
        { base := ProofBuilder.restrictTransition ctxFn crypto codec
            (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy tr.base,
          abs := tr.abs } →
      (AbstractLogManager.nextNode (pc.first (AbstractProtocol2Sum.codec1 codec)) crypto
          (AbstractProtocol2Sum.codec1 codec) S T x n.first).ledger.exec =
        (AbstractCore.nextNode (apcall pc codec) crypto codec (astOf codec st)
          { base := tr.base, abs := reftr crypto codec st tr qy } x
          ((astOf codec st).nodes[x]!.get!)).ledger.exec := by
    intro S T hS hT
    subst hS hT
    have hN := nodeOk pc crypto codec st tr qy x ⟨hinv, hqv, hidl.1, hidl.2, trivial⟩
    have hgn : st.nodes[x]!.get hidl.2 = n :=
      honest_unique (honest_get! hidl.1 hidl.2) hn
    simp only [hgn] at hN
    rw [ast_get! codec st x n hn]
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g =>
      simp only [AbstractLogManager.nextNode, AbstractCore.nextNode,
        AbstractProtocol2Sum.transition1, ProofBuilder.restrictTransition,
        AbstractProtocol2Sum.wrapTransition, AbstractProtocol2Sum.lockstep1]
      rfl
    | local_ d cctx l =>
      have hL := congrArg (fun k => k.ledger.exec) hN
      exact hL
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    have := hc ⟨n.first, honest_state1 hn, haw, hexe, hrec1, hstab, fun h hn2 hhn2 hlog => by
      obtain ⟨n2, hn2', rfl⟩ := honest_state1_inv hhn2
      rcases hf h _ (ast_honest codec st h n2 hn2') hlog with h1 | -
      · exact Or.inl h1
      · right
        simp only [AbstractProtocol2Sum.transition1, ProofBuilder.restrictTransition,
          AbstractProtocol2Sum.wrapTransition, AbstractProtocol2Sum.lockstep1], by
      simp only [AbstractProtocol2Sum.transition1, ProofBuilder.restrictTransition,
        AbstractProtocol2Sum.wrapTransition, AbstractProtocol2Sum.lockstep1]⟩
    rw [get!_of_honest (honest_state1 hn)] at this
    exact lt_of_lt_of_eq this (hnext _ _ rfl rfl)
  | local_ dest cctx l =>
    obtain ⟨c1, hb, hc1⟩ := tr1_local codec crypto st dest cctx l abs qy
    have hcf : dest = x → ∀ q, qy = some q →
        q.second.holding () = decide (n.second.held.size > 0) := by
      intro hd q hq
      subst hd
      obtain ⟨e, hre, hq'⟩ := hqv.2 q hq
      simp only [LogServiceJoin.coreSpec, AbstractProtocol2Sum.spec, AbstractProtocol2Sum.QueryOk,
        AbstractLogManager.spec, AbstractCoreReq.spec, ProofBuilder.Vertex.build] at hq'
      exact ((crFacts_of (honest_state2 hn) hq'.2).rel hre).holding
    have hen1 : AbstractLogManager.SyncEnabled (pc.first (AbstractProtocol2Sum.codec1 codec))
        (AbstractProtocol2Sum.state1 st)
        (AbstractProtocol2Sum.transition1 codec
          (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 st
          { base := ProofBuilder.restrictTransition ctxFn crypto codec
              (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy
              (.local_ dest cctx l), abs := abs }) x num := by
      refine ⟨n.first, honest_state1 hn, haw, hexe, hrec1, hstab, ?_, ?_⟩
      · intro h hn2 hhn2 hlog
        obtain ⟨n2, hn2', rfl⟩ := honest_state1_inv hhn2
        rcases hf h _ (ast_honest codec st h n2 hn2') hlog with h1 | h1
        · exact Or.inl h1
        · right
          rw [hb]
          intro hd
          subst hd
          have hl2 := live_of_honest hn2'
          obtain ⟨q, rfl⟩ : ∃ q, qy = some q := Option.isSome_iff_exists.1 (hqv.1.1 hl2)
          rw [hc1 hl2 q rfl]
          exact h1 rfl
      · rw [hb]
        intro hd
        subst hd
        obtain ⟨q, rfl⟩ : ∃ q, qy = some q := Option.isSome_iff_exists.1 (hqv.1.1 hidl)
        rw [hc1 hidl q rfl]
        obtain ⟨hba, hrest⟩ := hctx rfl
        refine ⟨?_, hba, ?_⟩
        · show q.second.holding () = true
          rw [hcf rfl q rfl]
          exact decide_eq_true hheld'
        cases l with
        | timeout t => trivial
        | interrupt => trivial
        | message created src msg presigs =>
          obtain ⟨hrun, hdec, hstb⟩ := hrest
          simp only [l1Of]
          rcases hdm : codec.dec msg with _ | (mm | mm)
          · trivial
          · simp only
            refine ⟨hrun, fun h hn2 hhn2 hfet hd => ?_, fun sv hsv hlow hU => ?_⟩
            · obtain ⟨n2, hn2', rfl⟩ := honest_state1_inv hhn2
              exact hdec h _ (ast_honest codec st h n2 hn2') hfet hd
            · exact hstb sv hsv hlow hU
          · trivial
    have := hc hen1
    rw [get!_of_honest (honest_state1 hn)] at this
    exact lt_of_lt_of_eq this (hnext _ _ rfl rfl)

theorem lmFairM_of (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private)
    (tr : AbstractNetwork.Transition CoreAPI.Context Nonce
      (JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
        AbstractCoreReq.ExtraTransition))
    (qy : Option (JoinProgram2Sum.X2 LMQuery CRQuery))
    (hinv : Invar crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec (qokE pc crypto codec) st tr.base qy)
    (t : AbstractLogManager.Task)
    (hc : ProofBuilder.Fair (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Tickp
      ((LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Fair crypto codec pc)
      (.extraF (.first t)) st
      { base := ProofBuilder.restrictTransition ctxFn crypto codec
          (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy tr.base,
        abs := tr.abs }) :
    LMFairM (apcall pc codec) crypto codec t (astOf codec st)
      { base := tr.base, abs := reftr crypto codec st tr qy } := by
  cases t with
  | syncF x num =>
    exact syncFairM_of pc crypto codec st tr qy hinv hqv x num hc
  | heartbeatF h => exact hbFairM_of pc crypto codec st tr qy hinv hqv h hc

end CoreView
