import Framework.Link.Spec
import Framework.HonestNodeProof
import Framework.Link.ParamsProof
import Framework.Link.AbstractProof
import Lib4.Payments.Spec
import Lib4.Pbft3.PaymentsImplementation
import Lib4.ReplicationService.Spec
import Framework.Std.Lemmas

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace PaymentsRestriction

abbrev Balances := PaymentsAPI.Balances

abbrev Txn := PaymentsAPI.Transaction

abbrev Receipt := PaymentsAPI.Receipt

abbrev ExtraState (P : Type) :=
    AbstractReplicationService.ExtraState P PaymentsAPI.serviceType

abbrev ExtraTransition (P : Type) :=
  AbstractReplicationService.ExtraTransition P PaymentsAPI.serviceType

abbrev Node := AbstractReplicationService.Node PaymentsAPI.serviceType

abbrev Task := AbstractReplicationService.Task

abbrev State (P : Type) :=
    AbstractReplicationService.State P PaymentsAPI.serviceType

abbrev Logged := ReplicationServiceAPI.Logged PaymentsAPI.serviceType

abbrev Context := ReplicationServiceAPI.Context Txn

abbrev Query := ReplicationServiceAPI.Query Txn Receipt

abbrev sig (PC P M : Type) :
    ProofBuilder.Sig PaymentsImplementation.ImplParameters PC M :=
  AbstractReplicationService.sig
    (PrivParams := RSMImplementation.PrivateParameters) PC P
    PaymentsAPI.serviceType M

abbrev Transition (P Nonce : Type) :=
  AbstractNetwork.Transition PaymentsAPI.Context Nonce (ExtraTransition P)

abbrev PrePrivateCall (M P : Type) :=
  Codec.Bytes M → AbstractReplicationService.PrivateCall P

noncomputable def cSpec {P M Nonce : Type} :
    AbstractReplicationService.Vertex (PrePrivateCall M P)
      RSMImplementation.PrivateParameters P PaymentsAPI.serviceType M Nonce :=
  AbstractReplicationService.spec PaymentsAPI.service

def interpretPrivateCall {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes M) : AbstractPayments.PrivateCall P :=
  { notify := (pcall0 codec).notify }

def interpretParams
    (params : AbstractReplicationService.Parameters PaymentsAPI.serviceType) :
    AbstractPayments.Parameters :=
  { init := params.init }

def interpretLedger (lmach : Logged) : AbstractPayments.Ledger :=
  { balances := lmach.mach, receipts := lmach.done }

def interpretExtra {M P : Type} (codec : Codec.Bytes M) (st : State P) :
    AbstractPayments.ExtraState P :=
  { params := interpretParams st.extra.params, priv := st.extra.priv,
    ledger := interpretLedger st.extra.lmach }

def interpretNode {M P : Type} (codec : Codec.Bytes M) (st : State P)
    (id : NodeID) (node : Node) : AbstractPayments.Node :=
  { issued := node.issued, notified := node.notified }

def interpretTransition {M P Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) : AbstractPayments.ExtraTransition P :=
  let priv := match tr.base with
    | .global .noop => st.extra.priv
    | _ => tr.abs.priv
  { priv := priv, batch := tr.abs.ops }

def measure_ {M P : Type} (codec : Codec.Bytes M) (task : AbstractPayments.Task)
    (st : State P) : Nat × ProofBuilder.AbstractTask Task :=
  (0, ProofBuilder.AbstractTask.extraF
    (AbstractReplicationService.Task.notifyF task.src task.cnt))

def Invar {M P Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : State P) : Prop :=
  True

abbrev Edge (P M Nonce : Type) :=
  ProofBuilder.AbstractEdge (ExtraState P) (AbstractPayments.ExtraState P)
    (ExtraTransition P)
    (AbstractPayments.ExtraTransition P) Node AbstractPayments.Node M Query
      PaymentsAPI.Context
    Nonce Task AbstractPayments.Task Nat

def refinement {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option PaymentsImplementation.ImplParameters))
    (crypto : Cryptosystem Nonce) : Edge P M Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition,
    measure := measure_,
    Invar := Invar }

noncomputable def proof {M P Nonce : Type} :
    ProofBuilder.Edge Nonce Nat (sig (PrePrivateCall M P) P M)
          (AbstractPayments.sig
          (PrivParams := RSMImplementation.PrivateParameters)
          (Codec.Bytes M → AbstractPayments.PrivateCall P) P M) :=
  { ref := refinement,
    cspec := AbstractReplicationService.proofSpec PaymentsAPI.service,
    aspec := AbstractPayments.proofSpec,
    apcall := interpretPrivateCall,
    prog := PaymentsImplementation.edge }

theorem mapParams_pp
    (aparams : List (Option PaymentsImplementation.ImplParameters)) :
    ProofBuilder.mapParams PaymentsImplementation.pp aparams = aparams := by
  apply List.ext_getElem
  · simp [ProofBuilder.mapParams]
  · intro i h1 h2
    simp only [ProofBuilder.mapParams, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    split <;> simp_all [PaymentsImplementation.pp]

theorem param_refinement
    (aparams : List (Option PaymentsImplementation.ImplParameters))
    (h : ProofBuilder.Params.Agree
        ReplicationServiceAPI.Parameters.toPublicParameters aparams) :
    ProofBuilder.Params.Agree
      ReplicationServiceAPI.Parameters.toPublicParameters
      (ProofBuilder.mapParams PaymentsImplementation.pp aparams) := by
  rw [mapParams_pp]
  exact h

theorem execAll_matches {P Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : State P)
    (ast : AbstractPayments.State P)
    (ops : List (Runtime.PublicKey × Txn)) (lmach : Logged)
    (h1 : ast.nodes.length = st.nodes.length)
    (h2 : ∀ i : Nat, i < st.nodes.length → st.nodes[i]!.isSome =
        ast.nodes[i]!.isSome)
    (h3 : ∀ i : Nat, ∀ h : i < st.nodes.length ∧ st.nodes[i]!.isSome = true,
      (ast.nodes[i]!.get ((h2 i h.1).symm.trans h.2)).issued =
        (st.nodes[i]!.get h.2).issued) :
    AbstractPayments.applyBatch crypto.members ast (interpretLedger lmach)
        ops =
      (AbstractReplicationService.execAll PaymentsAPI.service crypto st ops
        lmach).map interpretLedger := by
  induction ops generalizing lmach with
  | nil =>
    rw [AbstractPayments.applyBatch]
    rfl
  | cons x rest ih =>
    obtain ⟨k, op⟩ := x
    rw [AbstractPayments.applyBatch]
    simp only [AbstractReplicationService.execAll, List.length_cons,
      Nat.add_one_ne_zero,
      ↓reduceDIte, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    unfold AbstractPayments.apply
    cases hr : crypto.members.rank? k with
    | none => simp only [Option.map_none]
    | some src =>
    simp only [interpretLedger, h1]
    by_cases hb : src < st.nodes.length ∧ src < lmach.done.length
    · have hs := h2 src hb.1
      simp only [hb, and_self, ↓reduceIte]
      rcases hn : st.nodes[src]! with _ | n
      · have han : ast.nodes[src]! = none := by
          rw [hn] at hs
          cases h : ast.nodes[src]! with
          | none => rfl
          | some _ => rw [h] at hs; cases hs
        simp only [han, Option.isNone_none, true_or, ↓reduceIte]
        have := ih ⟨(PaymentsAPI.executor crypto.members lmach.mach
          ⟨k, op, lmach.done[src]!.length⟩).1,
          lmach.done.set src (lmach.done[src]! ++
            [(PaymentsAPI.executor crypto.members lmach.mach
                ⟨k, op, lmach.done[src]!.length⟩).2])⟩
        simpa [interpretLedger, PaymentsAPI.executor] using this
      · obtain ⟨an, han⟩ : ∃ an, ast.nodes[src]! = some an :=
          Option.isSome_iff_exists.mp (by rw [← hs, hn]; rfl)
        have hi : an.issued = n.issued := by
          have := h3 src ⟨hb.1, by simp [hn]⟩
          simp only [han, hn, Option.get_some] at this
          exact this
        have hex : ∀ c,
            (∃ node, HonestNode ast.nodes src node ∧ c < node.issued.length) ↔
            c < an.issued.length := fun c =>
          honestNode_exists_and (honestNode_iff_getElem!.2 han)
              (fun node => c < node.issued.length)
        by_cases hc : lmach.done[src]!.length < n.issued.length
        · simp only [han, hi, hc, Option.isNone_some,
            hex, or_true, ↓reduceIte, List.getElem?_eq_getElem hc,
            getElem!_pos n.issued (lmach.done[src]!.length) hc]
          have := ih ⟨(PaymentsAPI.executor crypto.members lmach.mach
              ⟨k, n.issued[lmach.done[src]!.length],
                  lmach.done[src]!.length⟩).1,
            lmach.done.set src (lmach.done[src]! ++
              [(PaymentsAPI.executor crypto.members lmach.mach
                ⟨k, n.issued[lmach.done[src]!.length],
                    lmach.done[src]!.length⟩).2])⟩
          simpa [interpretLedger, PaymentsAPI.executor] using this
        · simp only [han, hi, hc, Option.isNone_some, hex, or_false,
            Bool.false_eq_true,
            ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt hc),
              Option.map_none]
    · simp only [hb, ↓reduceIte, Option.map_none]

theorem side_conditions {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (aparams : List (Option PaymentsImplementation.ImplParameters)) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx :=
      AbstractPayments.spec (PrivParams := RSMImplementation.PrivateParameters)
      (Private := P) (Message := M) (Nonce := Nonce)
    Equivalence_.Relation avx.Eqvqy ∧
    ProofBuilder.QueryContextCompatible codec PaymentsImplementation.context
      vx.Eqvqy vx.Eqvctx ∧
    ProofBuilder.QueryEquivalencePreserved codec vx.Eqvqy avx.Eqvqy
      PaymentsImplementation.interface ∧
    ProofBuilder.ContextEquivalencePreserved codec
      PaymentsImplementation.context vx.Eqvqy vx.Eqvctx avx.Eqvctx ∧
    ProofBuilder.QueryValidCompatible avx.Eqvqy
      (avx.Qyp crypto codec (interpretPrivateCall pcall0)) := by
  exact ⟨ProofBuilder.relation_eq, ProofBuilder.queryContextCompatible_eq _ _,
    ProofBuilder.queryEquivalencePreserved_eq _ _,
    ProofBuilder.contextEquivalencePreserved_eq _ _,
      ProofBuilder.queryValidCompatible_eq _⟩

def absNode (node : Node) : AbstractPayments.Node :=
  { issued := node.issued, notified := node.notified }

theorem semiInterpretNodes_eq {M P : Type} (codec : Codec.Bytes M)
    (st : State P) : ProofBuilder.semiInterpretNodes interpretNode codec st =
      st.nodes.map (Option.map absNode) := by
  apply List.ext_getElem
  · simp [ProofBuilder.semiInterpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
      List.getElem_map, Fin.getElem_fin]
    split <;> simp_all [interpretNode, absNode]

theorem state_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (aparams : List (Option PaymentsImplementation.ImplParameters))
    (st : State P) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx :=
      AbstractPayments.spec (PrivParams := RSMImplementation.PrivateParameters)
      (Private := P) (Message := M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto
      codec interpretExtra interpretNode Invar (ProofBuilder.InitAt
          (ProofBuilder.mapParams PaymentsImplementation.pp aparams)
            (vx.Init pcall0
              (ProofBuilder.mapParams PaymentsImplementation.pp aparams)))
      (ProofBuilder.PublicInit aparams
          (avx.Init (interpretPrivateCall pcall0) aparams)) vx.Tickp
        avx.Tickp st := by
  refine ⟨fun hinit => ⟨trivial, ?_⟩, fun _ => trivial⟩
  obtain ⟨-, hp, hm, hd, hn⟩ := hinit
  have hlen :
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).nodes.length = st.nodes.length := by
    simp [ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes]
  refine ⟨?_, hm, by rw [hlen]; exact hd, ?_⟩
  · rw [mapParams_pp] at hp
    exact hp
  intro id node h
  have hnodes :
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).nodes = List.map (Option.map absNode) st.nodes := by
    simp [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_eq]
  rw [hnodes] at h
  obtain ⟨n, hn', rfl⟩ := honestNode_map.1 h
  exact hn id n hn'

theorem notifications_receipts {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : State P) (id : NodeID) (evt : Event) (n : Node) :
    AbstractReplicationService.notifications (pcall0 codec) crypto st id evt n =
      AbstractPayments.receipts (interpretPrivateCall pcall0 codec) crypto
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st) id evt (absNode n) := by
  cases evt with
  | message msg sigs =>
    simp only [AbstractReplicationService.notifications,
        AbstractPayments.receipts]
    cases crypto.members.key? id with
    | none => rfl
    | some k =>
    simp only
    split
    next h1 =>
      split
      · rfl
      next h2 => exact absurd h1 h2
    next h1 =>
      split
      next h2 => exact absurd h2 h1
      · rfl
  | interrupt => rfl
  | timeout t => rfl

theorem query_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (aparams : List (Option PaymentsImplementation.ImplParameters))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx :=
      AbstractPayments.spec (PrivParams := RSMImplementation.PrivateParameters)
      (Private := P) (Message := M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec
      Invar (vx.Qyp crypto codec pcall0)
        (avx.Qyp crypto codec (interpretPrivateCall pcall0))
      interpretExtra interpretNode PaymentsImplementation.interface st
        id evt qy := by
  intro vx avx
  rintro ⟨-, hq⟩
  simp only [vx, cSpec, AbstractReplicationService.spec,
    AbstractReplicationService.QueryValid] at hq
  simp only [avx, AbstractPayments.spec, AbstractPayments.QueryValid]
  have hnodes :
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).nodes = List.map (Option.map absNode) st.nodes := by
    simp [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_eq]
  rw [hnodes, ifHonest_map]
  rcases hn : st.nodes[id]? with _ | _ | n
  · simp only [ifHonest, hn]
  · simp only [ifHonest, hn]
  · simp only [ifHonest, hn] at hq ⊢
    rw [← notifications_receipts, ← hq.2]
    rfl

theorem execAll_matches_at {M P Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : State P)
    (ops : List (Runtime.PublicKey × Txn)) :
    AbstractPayments.applyBatch crypto.members
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st) (interpretLedger st.extra.lmach) ops =
      (AbstractReplicationService.execAll PaymentsAPI.service crypto st ops
        st.extra.lmach).map interpretLedger := by
  have h1 :
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).nodes.length = st.nodes.length := by
    simp [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_eq]
  have h2 : ∀ i : Nat, i < st.nodes.length → st.nodes[i]!.isSome =
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).nodes[i]!.isSome := by
    intro i _
    simp only [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_eq,
      List.getElem!_map_optionMap, Option.isSome_map]
  have := execAll_matches crypto st _ ops st.extra.lmach h1 h2 (by
    intro i h
    simp only [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_eq,
      List.getElem!_map_optionMap, Option.get_map]
    rfl)
  exact this

theorem transition_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (aparams : List (Option PaymentsImplementation.ImplParameters))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx :=
      AbstractPayments.spec (PrivParams := RSMImplementation.PrivateParameters)
      (Private := P) (Message := M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx.ctx0
      PaymentsImplementation.context Invar interpretExtra interpretNode
        interpretTransition
      (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCall pcall0))
        (vx.node' crypto codec pcall0) vx.Tickp
        (vx.Qyp crypto codec pcall0) (fun _ _ => True)
      st tr qy := by
  intro vx avx
  rintro ⟨-, -⟩
  refine ⟨trivial, ?_⟩
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · cases g <;> simp [vx, avx, cSpec, AbstractReplicationService.spec,
        AbstractPayments.spec,
        ProofBuilder.next, ProofBuilder.restrictTransition,
        AbstractReplicationService.nextBase, AbstractPayments.nextBase,
          interpretExtra,
        interpretTransition, ProofBuilder.semiInterpretStateExtra]
  · have hm := execAll_matches_at crypto codec st abs.ops
    have he :
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).extra.ledger = interpretLedger st.extra.lmach := rfl
    have hb : (interpretTransition crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy).batch = abs.ops := rfl
    simp only [vx, avx, cSpec, AbstractReplicationService.spec,
      AbstractPayments.spec, ProofBuilder.next, ProofBuilder.restrictTransition,
      AbstractReplicationService.nextBase, AbstractPayments.nextBase,
      he, hb, hm]
    cases AbstractReplicationService.execAll PaymentsAPI.service crypto st
      abs.ops st.extra.lmach <;> simp [interpretExtra, interpretTransition,
          ProofBuilder.semiInterpretStateExtra]

theorem transition_node_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M)
    (aparams : List (Option PaymentsImplementation.ImplParameters))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (id : NodeID) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx :=
      AbstractPayments.spec (PrivParams := RSMImplementation.PrivateParameters)
      (Private := P) (Message := M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0
      PaymentsImplementation.context Invar interpretExtra interpretNode
        interpretTransition
      (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCall pcall0))
        (vx.node' crypto codec pcall0)
        (avx.node' crypto codec (interpretPrivateCall pcall0)) vx.Tickp
        (vx.Qyp crypto codec pcall0) (fun _ _ => True)
      st tr qy id := by
  intro vx avx h
  obtain ⟨-, hqv, hid, hs, -⟩ := h
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · rfl
  · simp only [vx, avx, cSpec, AbstractReplicationService.spec,
      AbstractPayments.spec,
      ProofBuilder.restrictTransition, AbstractReplicationService.nextNode,
      AbstractPayments.nextNode]
    by_cases hd : dest = id
    · subst hd
      obtain ⟨q, rfl⟩ : ∃ q, qy = some q :=
        Option.isSome_iff_exists.mp (hqv.1.mp ⟨hid, hs⟩)
      cases l with
      | interrupt =>
        simp only [not_true_eq_false, ↓reduceIte,
            PaymentsImplementation.context, interpretNode]
        cases ctx.issue () <;> rfl
      | timeout t => simp [interpretNode]
      | message created src msg presigs =>
        simp only [not_true_eq_false, ↓reduceIte, EnumeratedNetwork.transitionEvent]
        cases crypto.members.key? dest with
        | none => rfl
        | some k =>
        simp only
        split
        next h1 =>
          rw [ite_eq_left ?hc]
          · rfl
          case hc => exact h1
        next h1 =>
          rw [ite_eq_right ?hc]
          · rfl
          case hc => exact h1
    · simp [hd, interpretNode]

theorem transition_task_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M)
    (aparams : List (Option PaymentsImplementation.ImplParameters))
    (atask : AbstractPayments.Task) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx :=
      AbstractPayments.spec (PrivParams := RSMImplementation.PrivateParameters)
      (Private := P) (Message := M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec vx.ctx0 PaymentsImplementation.context Invar Orders.Nat_
        interpretExtra interpretNode
      interpretTransition measure_ (vx.extra' crypto codec pcall0)
        (vx.node' crypto codec pcall0) vx.Tickp (vx.Qyp crypto codec pcall0)
        (vx.Fair crypto codec pcall0)
        (avx.Fair crypto codec (interpretPrivateCall pcall0))
        (fun _ _ => True) atask st tr qy := by
  intro vx avx _
  simp only [measure_]
  by_cases hf : AbstractReplicationService.Fair (pcall0 codec) crypto
      ⟨atask.src, atask.cnt⟩ st
    { base := ProofBuilder.restrictTransition PaymentsImplementation.context
        crypto codec vx.ctx0 qy tr.base, abs := tr.abs }
  · left
    simp only [avx, AbstractPayments.spec, AbstractPayments.Fair,
      AbstractPayments.FairNotifyHelper]
    intro node hnode hpre
    have hnodes :
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).nodes = List.map (Option.map absNode) st.nodes := by
      simp [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_eq]
    obtain ⟨i, hi, hnode⟩ := hnode
    rw [hnodes] at hnode
    obtain ⟨n, hn, rfl⟩ := honestNode_map.1 hnode
    have := hf n ⟨i, hi, hn⟩ hpre
    rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
    · exact this.elim
    · cases l with
      | message created src msg presigs =>
        simp only [ProofBuilder.restrictTransition, EnumeratedNetwork.transitionEvent]
            at this ⊢
        exact ⟨this.1, this.2.1, this.2.2⟩
      | interrupt => exact this.elim
      | timeout t => exact this.elim
  · right; right
    refine ⟨?_, trivial, trivial⟩
    simpa [ProofBuilder.Fair, vx, cSpec, AbstractReplicationService.spec]
        using hf

def Traverses {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (aparams : List (Option PaymentsImplementation.ImplParameters)) : Prop :=
  let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
  let avx :=
    AbstractPayments.spec (PrivParams := RSMImplementation.PrivateParameters)
    (Private := P) (Message := M) (Nonce := Nonce)
  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall0 aparams crypto)
    PaymentsImplementation.context PaymentsImplementation.interface
    (ProofBuilder.mapParams PaymentsImplementation.pp aparams) aparams vx pcall0
      avx (interpretPrivateCall pcall0) none none

theorem traversal {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (aparams : List (Option PaymentsImplementation.ImplParameters)) :
    Traverses pcall0 crypto codec aparams := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ :=
      side_conditions (Nonce := Nonce) pcall0 crypto codec aparams
  exact ⟨Orders.nat_spec, hs1, hs2, hs3, hs4, hs5,
    fun st => state_condition_at pcall0 crypto codec aparams st,
    fun st id evt qy => query_condition_at pcall0 crypto codec
      aparams st id evt qy,
    fun st tr qy => transition_condition_at pcall0 crypto codec
      aparams st tr qy,
    fun st tr qy id => transition_node_condition_at pcall0 crypto codec
      aparams st tr qy id,
    fun atask st tr qy => transition_task_condition_at pcall0 crypto codec
      aparams atask st tr qy,
    fun _ _ _ _ => trivial⟩

theorem proof_ok {M P Nonce : Type} [DecidableEq M] :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params _
  exact ⟨param_refinement params, traversal pcall crypto codec params⟩

end PaymentsRestriction
