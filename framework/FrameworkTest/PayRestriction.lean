import Framework.Link.Spec
import Framework.Link.AbstractProof
import FrameworkTest.PaySpec
import FrameworkTest.PayImplementation
import FrameworkTest.ServiceSpec
import Framework.Std.Lemmas

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace PayRestriction

abbrev Balances := PayAPI.Balances

abbrev Txn := PayAPI.Transaction

abbrev Receipt := PayAPI.Receipt

abbrev ExtraState (P : Type) :=
    AbstractService.ExtraState P Balances Txn Receipt

abbrev ExtraTransition (P : Type) := AbstractService.ExtraTransition P Txn

abbrev Node := AbstractService.Node Txn

abbrev Task := AbstractService.Task Txn

abbrev State (P : Type) := AbstractService.State P Balances Txn Receipt

abbrev Logged := AbstractService.Logged Balances Receipt

abbrev Context := ServiceAPI.Context Txn

abbrev Query := ServiceAPI.Query Txn Receipt

abbrev sig (PC P M : Type) : ProofBuilder.Sig PayAPI.Parameters PC M :=
  .mk (ExtraState P) (ExtraTransition P) Node Context Query Task

abbrev Transition (P Nonce : Type) :=
  AbstractNetwork.Transition PayAPI.Context Nonce (ExtraTransition P)

abbrev PrePrivateCall (M P : Type) :=
  Codec.Bytes M → AbstractService.PrivateCall P Txn Receipt

noncomputable def cSpec {P M Nonce : Type} :
    AbstractService.Vertex (PrePrivateCall M P) P Balances Txn Receipt M
      Nonce :=
  AbstractService.spec PayAPI.executor

def interpretPrivateCall {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes M) : AbstractPay.PrivateCall P :=
  { notify := (pcall0 codec).notify }

def interpretParams (params : AbstractService.Parameters Balances) :
    AbstractPay.Parameters :=
  { size := params.size, capacity := params.capacity, allotment :=
      params.allotment,
    period := params.period, window := params.window, init := params.init }

def interpretLedger (lmach : Logged) : AbstractPay.Ledger :=
  { balances := lmach.mach, receipts := lmach.done }

def interpretExtra {M P : Type} (codec : Codec.Bytes M) (st : State P) :
    AbstractPay.ExtraState P :=
  { params := interpretParams st.extra.params, priv := st.extra.priv,
    ledger := interpretLedger st.extra.lmach }

def interpretNode {M P : Type} (codec : Codec.Bytes M) (st : State P)
    (id : NodeID) (node : Node) : AbstractPay.Node :=
  { issued := node.issued, notified := node.notified }

def interpretTransition {M P Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) : AbstractPay.ExtraTransition P :=
  let priv := match tr.base with
    | .global .noop => st.extra.priv
    | _ => tr.abs.priv
  { priv := priv, batch := tr.abs.ops }

def measure_ {M P : Type} (codec : Codec.Bytes M) (task : AbstractPay.Task)
    (st : State P) : Nat × ProofBuilder.AbstractTask Task :=
  (0, ProofBuilder.AbstractTask.extraF
    (AbstractService.Task.notifyF { src := task.src, cnt := task.cnt }))

def Invar {M P Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : State P) : Prop :=
  True

abbrev Edge (P M Nonce : Type) :=
  ProofBuilder.AbstractEdge (ExtraState P) (AbstractPay.ExtraState P)
    (ExtraTransition P)
    (AbstractPay.ExtraTransition P) Node AbstractPay.Node M Query PayAPI.Context
    Nonce Task AbstractPay.Task Nat

def refinement {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option PayAPI.Parameters))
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
    (AbstractPay.sig (Codec.Bytes M → AbstractPay.PrivateCall P) P M) :=
  { ref := refinement,
    cspec :=
      { ParamsOk := AbstractService.ParamsOk,
        vx := AbstractService.specAt (Private := P) (Machine := Balances)
          (Operation := Txn) (Result := Receipt) (Message := M) (Nonce := Nonce)
          PayAPI.executor },
    aspec := { ParamsOk := AbstractPay.ParamsOk, vx := AbstractPay.spec },
    apcall := interpretPrivateCall,
    prog := PayImplementation.edge }

theorem mapParams_pp (aparams : List (Option PayAPI.Parameters)) :
    ProofBuilder.mapParams PayImplementation.pp aparams = aparams := by
  apply List.ext_getElem
  · simp [ProofBuilder.mapParams]
  · intro i h1 h2
    simp only [ProofBuilder.mapParams, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    split <;> simp_all [PayImplementation.pp]

theorem param_refinement (aparams : List (Option PayAPI.Parameters))
    (h : AbstractPay.ParamsOk aparams) : AbstractService.ParamsOk
      (ProofBuilder.mapParams PayImplementation.pp aparams) := by
  rw [mapParams_pp]
  exact h

theorem execAll_matches {P : Type} (st : State P) (ast : AbstractPay.State P)
    (ops : List (NodeID × Txn)) (lmach : Logged)
    (h1 : ast.nodes.length = st.nodes.length)
    (h2 : ∀ i : Nat, i < st.nodes.length → st.nodes[i]!.isSome =
        ast.nodes[i]!.isSome)
    (h3 : ∀ i : Nat, ∀ h : i < st.nodes.length ∧ st.nodes[i]!.isSome = true,
      (ast.nodes[i]!.get ((h2 i h.1).symm.trans h.2)).issued =
        (st.nodes[i]!.get h.2).issued) :
    let (l, ok) := AbstractService.execAll PayAPI.executor st ops lmach true
    AbstractPay.applyBatch ast (interpretLedger lmach) ops =
      if ok then some (interpretLedger l) else none := by
  induction ops generalizing lmach with
  | nil =>
    rw [AbstractService.execAll, AbstractPay.applyBatch]
    simp
  | cons x rest ih =>
    obtain ⟨src, op⟩ := x
    rw [AbstractService.execAll, AbstractPay.applyBatch]
    simp only [List.length_cons, Nat.add_one_ne_zero,
      ↓reduceDIte, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero,
        List.drop_succ_cons,
      List.drop_zero]
    unfold AbstractPay.apply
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
        have :=
          ih ⟨(PayAPI.executor lmach.mach ⟨src, op, lmach.done[src]!.length⟩).1,
          lmach.done.set src (lmach.done[src]! ++ [(PayAPI.executor lmach.mach
                ⟨src, op, lmach.done[src]!.length⟩).2])⟩
        simpa [interpretLedger, PayAPI.executor] using this
      · obtain ⟨an, han⟩ : ∃ an, ast.nodes[src]! = some an :=
          Option.isSome_iff_exists.mp (by rw [← hs, hn]; rfl)
        have hi : an.issued = n.issued := by
          have := h3 src ⟨hb.1, by simp [hn]⟩
          simp only [han, hn, Option.get_some] at this
          exact this
        by_cases hc : lmach.done[src]!.length < n.issued.length
        · simp only [han, hi, hc, Option.isNone_some, Option.isSome_some,
            Option.get_some, exists_const, or_true, ↓reduceIte, ↓reduceDIte,
            getElem!_pos n.issued (lmach.done[src]!.length) hc]
          have := ih ⟨(PayAPI.executor lmach.mach
              ⟨src, n.issued[lmach.done[src]!.length],
                  lmach.done[src]!.length⟩).1,
            lmach.done.set src (lmach.done[src]! ++ [(PayAPI.executor lmach.mach
                ⟨src, n.issued[lmach.done[src]!.length],
                    lmach.done[src]!.length⟩).2])⟩
          simpa [interpretLedger, PayAPI.executor] using this
        · simp only [han, hi, hc, Option.isNone_some, Option.isSome_some,
            Option.get_some,
            exists_const, or_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    · simp only [hb, ↓reduceIte, Bool.false_eq_true]

theorem side_conditions {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (aparams : List (Option PayAPI.Parameters)) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx := AbstractPay.spec (Private := P) (Message := M) (Nonce := Nonce)
    Equivalence_.Relation avx.Eqvqy ∧
    ProofBuilder.QueryContextCompatible codec PayImplementation.context vx.Eqvqy
      vx.Eqvctx ∧
    ProofBuilder.QueryEquivalencePreserved codec vx.Eqvqy avx.Eqvqy
      PayImplementation.interface ∧
    ProofBuilder.ContextEquivalencePreserved codec
      PayImplementation.context vx.Eqvqy vx.Eqvctx avx.Eqvctx ∧
    ProofBuilder.QueryValidCompatible avx.Eqvqy
      (avx.Qyp crypto codec (interpretPrivateCall pcall0)) := by
  exact ⟨ProofBuilder.relation_eq, ProofBuilder.queryContextCompatible_eq _ _,
    ProofBuilder.queryEquivalencePreserved_eq _ _,
    ProofBuilder.contextEquivalencePreserved_eq _ _,
      ProofBuilder.queryValidCompatible_eq _⟩

def absNode (node : Node) : AbstractPay.Node :=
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
    (aparams : List (Option PayAPI.Parameters)) (st : State P) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx := AbstractPay.spec (Private := P) (Message := M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto
      codec interpretExtra
      interpretNode Invar
        (vx.Init pcall0 (ProofBuilder.mapParams PayImplementation.pp aparams))
        (avx.Init (interpretPrivateCall pcall0) aparams) vx.Tickp
        avx.Tickp st := by
  refine ⟨fun hinit => ⟨trivial, ?_⟩, fun _ => trivial⟩
  obtain ⟨hm, hd, hn⟩ := hinit
  refine ⟨hm, hd, ?_⟩
  intro id h
  simp only [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_eq,
    List.getElem!_map_optionMap, Option.get_map] at h ⊢
  simp only [Option.isSome_map] at h
  have := hn id ⟨by simpa using h.1, h.2⟩
  exact ⟨this.1, this.2⟩

theorem notifications_receipts {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes M)
    (st : State P) (id : NodeID) (evt : Event) (n : Node) :
    AbstractService.notifications (pcall0 codec) st id evt n =
      AbstractPay.receipts (interpretPrivateCall pcall0 codec)
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st) id evt (absNode n) := by
  cases evt with
  | message msg sigs =>
    simp only [AbstractService.notifications, AbstractPay.receipts]
    split
    next h1 =>
      split
      · exact Dafny.Seq.gen_eq_slice _ _ _ h1.2.2
      next h2 => exact absurd h1 h2
    next h1 =>
      split
      next h2 => exact absurd h2 h1
      · rfl
  | interrupt => rfl
  | timeout t => rfl

theorem query_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (aparams : List (Option PayAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx := AbstractPay.spec (Private := P) (Message := M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec
      Invar (vx.Qyp crypto codec pcall0)
        (avx.Qyp crypto codec (interpretPrivateCall pcall0))
      interpretExtra interpretNode PayImplementation.interface st
        id evt qy := by
  intro vx avx
  rintro ⟨-, hq⟩
  simp only [vx, cSpec, AbstractService.spec, AbstractService.QueryValid] at hq
  simp only [avx, AbstractPay.spec, AbstractPay.QueryValid]
  split
  next h =>
    have h' : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
      simp only [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_eq,
        List.getElem!_map_optionMap, Option.isSome_map, List.length_map] at h
      exact h
    simp only [h', and_self, ↓reduceDIte] at hq
    have hg :
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).nodes[id]!.get h.2 = absNode (st.nodes[id]!.get h'.2) := by
      simp only [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_eq,
        List.getElem!_map_optionMap, Option.get_map]
    rw [hg, ← notifications_receipts, ← hq.2]
    rfl
  · trivial

theorem execAll_matches_at {M P : Type} (codec : Codec.Bytes M) (st : State P)
    (ops : List (NodeID × Txn)) : AbstractPay.applyBatch
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st) (interpretLedger st.extra.lmach) ops =
      if (AbstractService.execAll PayAPI.executor st ops st.extra.lmach true).2
      then some (interpretLedger
        (AbstractService.execAll PayAPI.executor st ops st.extra.lmach true).1)
      else none := by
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
  have := execAll_matches st _ ops st.extra.lmach h1 h2 (by
    intro i h
    simp only [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_eq,
      List.getElem!_map_optionMap, Option.get_map]
    rfl)
  exact this

theorem transition_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (aparams : List (Option PayAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx := AbstractPay.spec (Private := P) (Message := M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx.ctx0
      PayImplementation.context Invar interpretExtra interpretNode
        interpretTransition
      (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCall pcall0))
        (vx.node' crypto codec pcall0) vx.Tickp
        (vx.Qyp crypto codec pcall0)
        (fun _ _ => True) st tr qy := by
  intro vx avx
  rintro ⟨-, -, -⟩
  refine ⟨trivial, ?_⟩
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · cases g <;> simp [vx, avx, cSpec, AbstractService.spec, AbstractPay.spec,
        ProofBuilder.next, ProofBuilder.restrictTransition,
        AbstractService.nextBase, AbstractPay.nextBase, interpretExtra,
        interpretTransition, ProofBuilder.semiInterpretStateExtra]
  · have hm := execAll_matches_at codec st abs.ops
    have he :
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).extra.ledger = interpretLedger st.extra.lmach := rfl
    have hb : (interpretTransition crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy).batch = abs.ops := rfl
    simp only [vx, avx, cSpec, AbstractService.spec, AbstractPay.spec,
      ProofBuilder.next, ProofBuilder.restrictTransition,
      AbstractService.nextBase, AbstractPay.nextBase,
      he, hb, hm]
    cases (AbstractService.execAll PayAPI.executor st abs.ops st.extra.lmach
      true).2 <;>
      simp [interpretExtra, interpretTransition,
          ProofBuilder.semiInterpretStateExtra]

theorem transition_node_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (aparams : List (Option PayAPI.Parameters))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (id : NodeID) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx := AbstractPay.spec (Private := P) (Message := M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0
      PayImplementation.context Invar interpretExtra interpretNode
        interpretTransition
      (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCall pcall0))
        (vx.node' crypto codec pcall0)
        (avx.node' crypto codec (interpretPrivateCall pcall0)) vx.Tickp
        (vx.Qyp crypto codec pcall0)
        (fun _ _ => True) st tr qy id := by
  intro vx avx h
  obtain ⟨-, hqv, hid, hs, -⟩ := h
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · rfl
  · simp only [vx, avx, cSpec, AbstractService.spec, AbstractPay.spec,
      ProofBuilder.restrictTransition, AbstractService.nextNode,
      AbstractPay.nextNode]
    by_cases hd : dest = id
    · subst hd
      obtain ⟨q, rfl⟩ : ∃ q, qy = some q :=
        Option.isSome_iff_exists.mp (hqv.1.mp ⟨hid, hs⟩)
      cases l with
      | interrupt =>
        simp only [not_true_eq_false, ↓reduceIte,
            PayImplementation.context, interpretNode]
        cases ctx.issue () <;> rfl
      | timeout t => simp [interpretNode]
      | message created src msg presigs =>
        simp only [not_true_eq_false, ↓reduceIte, EnumeratedNetwork.transitionEvent]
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
    (codec : Codec.Bytes M) (aparams : List (Option PayAPI.Parameters))
    (atask : AbstractPay.Task) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx := AbstractPay.spec (Private := P) (Message := M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec vx.ctx0
      PayImplementation.context Invar Orders.Nat_ interpretExtra interpretNode
      interpretTransition measure_ (vx.extra' crypto codec pcall0)
        (vx.node' crypto codec pcall0) vx.Tickp (vx.Qyp crypto codec pcall0)
        (vx.Fair crypto codec pcall0)
        (avx.Fair crypto codec (interpretPrivateCall pcall0))
        (fun _ _ => True) atask st tr
      qy := by
  intro vx avx _
  simp only [measure_]
  by_cases hf : AbstractService.FairNotifyHelper crypto (pcall0 codec) st
    { base := ProofBuilder.restrictTransition PayImplementation.context crypto
        codec vx.ctx0 qy tr.base, abs := tr.abs } atask.src atask.cnt
  · left
    simp only [avx, AbstractPay.spec, AbstractPay.Fair,
      AbstractPay.FairNotifyHelper]
    intro h hpre
    have h' : atask.src < st.nodes.length ∧
        st.nodes[atask.src]!.isSome = true := by
      simp only [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_eq,
        List.getElem!_map_optionMap, Option.isSome_map, List.length_map] at h
      exact h
    have hg :
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).nodes[atask.src]!.get h.2 =
          absNode (st.nodes[atask.src]!.get h'.2) := by
      simp only [ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_eq,
        List.getElem!_map_optionMap, Option.get_map]
    rw [hg] at hpre ⊢
    have := hf h' hpre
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
    simpa [ProofBuilder.Fair, vx, cSpec, AbstractService.spec,
      AbstractService.Fair] using hf

def Traverses {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (aparams : List (Option PayAPI.Parameters)) : Prop :=
  let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
  let avx := AbstractPay.spec (Private := P) (Message := M) (Nonce := Nonce)
  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall0 aparams crypto)
    PayImplementation.context PayImplementation.interface
    (ProofBuilder.mapParams PayImplementation.pp aparams) aparams vx pcall0 avx
      (interpretPrivateCall pcall0) none none

theorem traversal {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (aparams : List (Option PayAPI.Parameters)) :
    Traverses pcall0 crypto codec aparams := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ :=
      side_conditions (Nonce := Nonce) pcall0 crypto codec aparams
  exact ⟨Orders.nat_spec, hs1, hs2, hs3, hs4, hs5,
    fun st => (state_condition_at pcall0 crypto codec aparams st).initAt _,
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

end PayRestriction
