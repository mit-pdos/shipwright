import Lib4H.HSLogService.LedgerSpec
import Lib4.ReplicatedLogService.Position

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open ReplicatedLogServiceRestriction (toPos posState NodeFold ExecOk step_facts
  step_cmds roomFor_pos mem_ite_singleton ite_inst filter_congr_set
  nextLog_pos nextVouched_pos nextVouchedVals_pos)

namespace HotStuffLogServiceRestriction

variable {Private Nonce : Type}

noncomputable def advanceOfL (wf : Runtime.Message → Bool)
    (pcall : HSLedgerLogService.PrivateCall Private)
    (st : HSLedgerLogService.State Private) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : HSLedgerLogService.Node) :
    Option AbstractReplicatedLogService.Advance :=
  match evt with
  | .message _ _ =>
    some { stepped := (HSLedgerLogService.run wf st.extra.params.issuers
              n.ledger
              (HSLedgerLogService.recorded pcall st id evt chk)).1.exec,
           install := none }
  | _ => none

theorem init_pos (st : HSLedgerLogService.State Private)
    (h : HSLedgerLogService.Init st) :
    AbstractReplicatedLogService.Init (posState st) :=
  ReplicatedLogServiceRestriction.init_pos st h

theorem recorded_inLog (pcall : HSLedgerLogService.PrivateCall Private)
    (st : HSLedgerLogService.State Private) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    let d := HSLedgerLogService.recorded pcall st id evt chk
    d.isSome = true → Dafny.IMap.Mem st.extra.log d.get!.1 ∧
      (st.extra.log d.get!.1).get! = d.get!.2 := by
  intro d hs
  simp only [d, HSLedgerLogService.recorded] at hs ⊢
  generalize pcall.decision st.extra.priv id evt chk = e at hs ⊢
  rcases e with _ | dv
  · simp at hs
  · simp only at hs ⊢
    split at hs
    · next hc =>
      rw [ite_eq_left hc]
      obtain ⟨hm, hv⟩ := hc
      refine ⟨hm, ?_⟩
      simp only [Option.get!_some]
      rw [← hv]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hm
      simp [Dafny.IMap.get, hx]
    · simp at hs

theorem advanceOfL_ok (wf : Runtime.Message → Bool)
    (pcall : HSLedgerLogService.PrivateCall Private)
    (st : HSLedgerLogService.State Private) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : HSLedgerLogService.Node)
    (hn : ExecOk wf st.extra.log st.extra.params.issuers n.ledger)
    (a : AbstractReplicatedLogService.Advance)
    (ha : advanceOfL wf pcall st id evt chk n = some a) :
    AbstractReplicatedLogService.AdvanceOk (posState st) (toPos n) a := by
  rcases evt with _ | _ | ⟨msg, sigs⟩
  · cases ha
  · cases ha
  simp only [advanceOfL, Option.some.injEq] at ha
  subst ha
  obtain ⟨hxl, hle, -, -⟩ := step_facts wf st.extra.log st.extra.params.issuers
    0 n.ledger
    (HSLedgerLogService.recorded pcall st id (.message msg sigs) chk) true hn
    (recorded_inLog pcall st id (.message msg sigs) chk)
  exact ⟨hle, fun k hk => hxl.2.2.2.2.2.1 k hk, fun c hc => by cases hc⟩

theorem advancedAt_pos (wf : Runtime.Message → Bool)
    (pcall : HSLedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private)
    (st : HSLedgerLogService.State Private) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : HSLedgerLogService.Node)
    (hn : ExecOk wf st.extra.log st.extra.params.issuers n.ledger)
    (hadv : pcallP.advance st.extra.priv id evt chk =
      advanceOfL wf pcall st id evt chk n) :
    AbstractReplicatedLogService.advancedAt pcallP (posState st) id evt chk
      (toPos n) = advanceOfL wf pcall st id evt chk n := by
  unfold AbstractReplicatedLogService.advancedAt
  rcases evt with _ | _ | ⟨msg, sigs⟩
  · rfl
  · rfl
  show (match pcallP.advance st.extra.priv id _ chk with
    | some a =>
      if AbstractReplicatedLogService.AdvanceOk (posState st) (toPos n) a
      then some a else none
    | none => none) = _
  rw [hadv]
  cases ha : advanceOfL wf pcall st id (.message msg sigs) chk n with
  | none => rfl
  | some a =>
    simp only
    rw [ite_eq_left (advanceOfL_ok wf pcall st id _ chk n hn a ha)]

theorem step_ledgers (wf : Runtime.Message → Bool)
    (pcall : HSLedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : HSLedgerLogService.State Private) (dest : NodeID)
    (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractReplicatedLogService.ExtraTransition Private)
    (n : HSLedgerLogService.Node)
    (hn : ExecOk wf st.extra.log st.extra.params.issuers n.ledger)
    (hadv : pcallP.advance st.extra.priv dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        ctx.checkRequest =
      advanceOfL wf pcall st dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        ctx.checkRequest n)
    (hT : ¬ (match (generalizing := false) l with
      | .timeout _ => True | _ => False)) :
    let tr : AbstractReplicatedLogService.Transition Private Nonce :=
      ⟨.local_ dest ctx l, abs⟩
    let xl := HSLedgerLogService.stepped wf pcall crypto st tr n
    let a := AbstractReplicatedLogService.advancedAt pcallP (posState st) dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
      ctx.checkRequest (toPos n)
    ExecOk wf st.extra.log st.extra.params.issuers xl ∧
      xl.exec = AbstractReplicatedLogService.steppedOf a (toPos n) ∧
      xl.exec = AbstractReplicatedLogService.reachOf a (toPos n) ∧
      xl.low = n.ledger.low := by
  intro tr xl a
  have ha : a = advanceOfL wf pcall st dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
      ctx.checkRequest n :=
    advancedAt_pos wf pcall pcallP st dest _ ctx.checkRequest n hn hadv
  cases l with
  | timeout t => exact absurd trivial hT
  | interrupt =>
    have hxl : xl = (ExecutionLedger.step wf st.extra.params.issuers 0 n.ledger
        (HSLedgerLogService.recorded pcall st dest .interrupt ctx.checkRequest)
        false).1 := rfl
    obtain ⟨hok, -, hlow, hf⟩ := step_facts wf st.extra.log
      st.extra.params.issuers 0 n.ledger _ false hn
      (recorded_inLog pcall st dest .interrupt ctx.checkRequest)
    rw [← hxl] at hok hlow hf
    have hna : a = none := by rw [ha]; rfl
    rw [hna]
    exact ⟨hok, (hf rfl).1, (hf rfl).1, hlow⟩
  | message cr src msg presigs =>
    have hd : ∀ d, HSLedgerLogService.recorded pcall st dest
        (EnumeratedNetwork.transitionEvent crypto
          (.local_ dest ctx (.message cr src msg presigs)))
          ctx.checkRequest = d →
        xl = (ExecutionLedger.step wf st.extra.params.issuers 0 n.ledger d
          true).1 := by
      intro d e; rw [← e]; rfl
    have hxl := hd _ rfl
    obtain ⟨hok, -, hlow, -⟩ := step_facts wf st.extra.log
      st.extra.params.issuers 0 n.ledger _ true hn
      (recorded_inLog pcall st dest _ ctx.checkRequest)
    rw [← hxl] at hok hlow
    have hav : a = some ⟨xl.exec, none⟩ := by
      rw [ha, hxl]
      rfl
    rw [hav]
    exact ⟨hok, rfl, rfl, hlow⟩

theorem nextNodeLocal_pos (wf : Runtime.Message → Bool)
    (pcall : HSLedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : HSLedgerLogService.State Private) (dest : NodeID)
    (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractReplicatedLogService.ExtraTransition Private)
    (n : HSLedgerLogService.Node) (hn : NodeFold wf st n)
    (hadv : pcallP.advance st.extra.priv dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        ctx.checkRequest =
      advanceOfL wf pcall st dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        ctx.checkRequest n) :
    let tr : AbstractReplicatedLogService.Transition Private Nonce :=
      ⟨.local_ dest ctx l, abs⟩
    toPos (HSLedgerLogService.nextNodeLocal wf pcall crypto st tr n) =
      AbstractReplicatedLogService.nextNodeLocal wf pcallP crypto (posState st)
        tr (toPos n) ∧
    ExecOk wf st.extra.log st.extra.params.issuers
      (HSLedgerLogService.nextNodeLocal wf pcall crypto st tr n).ledger := by
  intro tr
  by_cases hT : (match (generalizing := false) l with
    | .timeout _ => True | _ => False)
  · cases l with
    | timeout t => exact ⟨rfl, hn.1⟩
    | _ => exact hT.elim
  obtain ⟨hxl, hs, hr, -⟩ := step_ledgers wf pcall pcallP crypto st dest ctx l
    abs n hn.1 hadv hT
  have hcs : ∀ src, src < st.extra.params.issuers →
      ExecutionLedger.expected
        (HSLedgerLogService.stepped wf pcall crypto st tr n) src =
      AbstractReplicatedLogService.frontierAt wf (posState st)
        (AbstractReplicatedLogService.steppedOf
          (AbstractReplicatedLogService.advancedAt pcallP (posState st) dest
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
            ctx.checkRequest (toPos n)) (toPos n)) src := by
    intro src hsrc
    rw [← hs]; exact hxl.2.2.2.2.2.2 src hsrc
  have hcr : ∀ src, src < st.extra.params.issuers →
      ExecutionLedger.expected
        (HSLedgerLogService.stepped wf pcall crypto st tr n) src =
      AbstractReplicatedLogService.frontierAt wf (posState st)
        (AbstractReplicatedLogService.reachOf
          (AbstractReplicatedLogService.advancedAt pcallP (posState st) dest
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
            ctx.checkRequest (toPos n)) (toPos n)) src := by
    intro src hsrc
    rw [← hr]; exact hxl.2.2.2.2.2.2 src hsrc
  have hroom := fun k => roomFor_pos st n _ _ k hcs hn.2
  have hkey : ∀ k, k ∈ n.held → k.1 < st.extra.params.issuers := hn.2
  cases l with
  | timeout t => exact absurd trivial hT
  | interrupt =>
    refine ⟨?_, hxl⟩
    simp only [HSLedgerLogService.nextNodeLocal,
      AbstractReplicatedLogService.nextNodeLocal, tr, toPos]
    simp only [toPos, tr] at hroom hcr
    congr 1
    · refine filter_congr_set ?_ (fun k hk => ?_)
      · rcases ctx.incoming () with _ | c
        · rfl
        · simp only [LedgerLogService.AdmitOk,
            AbstractReplicatedLogService.AdmitOk, hroom]
          exact congrArg (· ∪ ∅) (congrArg (n.held ∪ ·) (ite_inst _ _ _ _))
      · have hk1 : k.1 < st.extra.params.issuers := by
          rcases Finset.mem_union.1 hk with hk | hk
          · rcases Finset.mem_union.1 hk with hk | hk
            · exact hkey k hk
            · revert hk
              rcases ctx.incoming () with _ | c
              · simp
              · intro hk
                obtain ⟨hP, rfl⟩ := mem_ite_singleton hk
                exact hP.1.1
          · simp at hk
        rw [hcr k.1 hk1]
  | message cr src msg presigs =>
    refine ⟨?_, hxl⟩
    simp only [HSLedgerLogService.nextNodeLocal,
      AbstractReplicatedLogService.nextNodeLocal, tr, toPos]
    simp only [toPos, tr] at hroom hcr
    congr 1
    · refine filter_congr_set ?_ (fun k hk => ?_)
      · rcases abs.relayed with _ | k
        · rfl
        · simp only [LedgerLogService.RelayOk,
            AbstractReplicatedLogService.RelayOk, hroom]
          exact congrArg (n.held ∪ ∅ ∪ ·) (ite_inst _ _ _ _)
      · have hk1 : k.1 < st.extra.params.issuers := by
          rcases Finset.mem_union.1 hk with hk | hk
          · rcases Finset.mem_union.1 hk with hk | hk
            · exact hkey k hk
            · simp at hk
          · revert hk
            rcases abs.relayed with _ | k'
            · simp
            · intro hk
              obtain ⟨hP, rfl⟩ := mem_ite_singleton hk
              exact hP.1.1
        rw [hcr k.1 hk1]

def StepFacts (wf : Runtime.Message → Bool)
    (pcall : HSLedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : HSLedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l => ∀ n, HonestNode st.nodes dest n →
    NodeFold wf st n ∧
    pcallP.advance st.extra.priv dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        ctx.checkRequest =
      advanceOfL wf pcall st dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        ctx.checkRequest n
  | .global _ => True

theorem cast_pos (wf : Runtime.Message → Bool)
    (pcall : HSLedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : HSLedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce)
    (hf : StepFacts wf pcall pcallP crypto st tr) :
    AbstractReplicatedLogService.cast_ wf pcallP crypto (posState st) tr =
      HSLedgerLogService.cast_ wf pcall crypto st tr := by
  rcases tr with ⟨_ | ⟨dest, ctx, l⟩, abs⟩
  · rfl
  simp only [StepFacts] at hf
  unfold AbstractReplicatedLogService.cast_ HSLedgerLogService.cast_
  dsimp only
  by_cases hT : (match (generalizing := false) l with
    | .timeout _ => True | _ => False)
  · exact (ite_eq_left hT).trans (ite_eq_left hT).symm
  refine (ite_eq_right hT).trans (Eq.trans ?_ (ite_eq_right hT).symm)
  rw [show (posState st).nodes = st.nodes.map (Option.map toPos) from rfl,
    ifHonest_map]
  rcases hdn : st.nodes[dest]? with _ | _ | n
  · simp only [ifHonest, hdn]
  · simp only [ifHonest, hdn]
  simp only [ifHonest, hdn]
  obtain ⟨hn, hadv⟩ := hf n hdn
  obtain ⟨hxl, hs, -, -⟩ := step_ledgers wf pcall pcallP crypto st dest ctx l
    abs n hn.1 hadv hT
  rw [← hs]
  have hcnt : ExecutionLedger.counters (HSLedgerLogService.stepped wf pcall
      crypto st ⟨.local_ dest ctx l, abs⟩ n) st.extra.params.issuers =
      AbstractReplicatedLogService.counterList
        (AbstractReplicatedLogService.frontierAt wf (posState st)
          (HSLedgerLogService.stepped wf pcall crypto st
            ⟨.local_ dest ctx l, abs⟩ n).exec) st.extra.params.issuers := by
    unfold ExecutionLedger.counters AbstractReplicatedLogService.counterList
    congr 1
    funext i
    exact hxl.2.2.2.2.2.2 i.val i.isLt
  rw [hcnt]
  simp only [toPos, ExecutionLedger.reaches]
  congr 1
  apply propext
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, gt_iff_lt]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩

theorem nextBase_pos (wf : Runtime.Message → Bool)
    (pcall : HSLedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : HSLedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce)
    (hf : StepFacts wf pcall pcallP crypto st tr) :
    AbstractReplicatedLogService.nextBase wf pcallP crypto (posState st) tr =
      HSLedgerLogService.nextBase wf pcall crypto st tr := by
  unfold AbstractReplicatedLogService.nextBase HSLedgerLogService.nextBase
    AbstractReplicatedLogService.nextCheckpoints
    HSLedgerLogService.nextCheckpoints
  rw [nextLog_pos, nextVouched_pos, nextVouchedVals_pos,
    cast_pos wf pcall pcallP crypto st tr hf]
  rfl

theorem nextNode_pos (wf : Runtime.Message → Bool)
    (pcall : HSLedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : HSLedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce) (id : NodeID)
    (n : HSLedgerLogService.Node) (hh : HonestNode st.nodes id n)
    (hf : StepFacts wf pcall pcallP crypto st tr) :
    toPos (HSLedgerLogService.nextNode wf pcall crypto st tr id n) =
      AbstractReplicatedLogService.nextNode wf pcallP crypto (posState st) tr id
        (toPos n) := by
  rcases tr with ⟨_ | ⟨dest, ctx, l⟩, abs⟩
  · rfl
  simp only [HSLedgerLogService.nextNode, AbstractReplicatedLogService.nextNode]
  by_cases hd : dest = id
  · subst hd
    simp only [↓reduceIte]
    obtain ⟨hn, hadv⟩ := hf n hh
    exact (nextNodeLocal_pos wf pcall pcallP crypto st dest ctx l abs n hn
      hadv).1
  · simp only [hd, ↓reduceIte]

theorem queryValidHelper_pos (wf : Runtime.Message → Bool)
    (pcall : HSLedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private)
    (st : HSLedgerLogService.State Private) (id : NodeID) (evt : Event)
    (q : ReplicatedLogServiceAPI.Query) (n : HSLedgerLogService.Node)
    (hn : ExecOk wf st.extra.log st.extra.params.issuers n.ledger)
    (hq : HSLedgerLogService.QueryValidHelper wf pcall st id evt q n)
    (hadv : ∀ chk, pcallP.advance st.extra.priv id evt chk =
      advanceOfL wf pcall st id evt chk n) :
    AbstractReplicatedLogService.QueryValidHelper wf pcallP (posState st) id evt
      q (toPos n) := by
  obtain ⟨hd, hi⟩ := hq
  refine ⟨fun chk => ?_, fun chk => ?_⟩
  · rw [advancedAt_pos wf pcall pcallP st id evt chk n hn (hadv chk), hd chk]
    rcases evt with _ | _ | ⟨msg, sigs⟩
    · rfl
    · rfl
    · simp only [advanceOfL]
      exact step_cmds wf st.extra.log st.extra.params.issuers 0
        n.ledger _ hn (recorded_inLog pcall st id _ chk)
  · rw [advancedAt_pos wf pcall pcallP st id evt chk n hn (hadv chk), hi chk]
    rcases evt with _ | _ | ⟨msg, sigs⟩
    · rfl
    · rfl
    · rfl

end HotStuffLogServiceRestriction
