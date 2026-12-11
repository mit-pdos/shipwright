import Lib4.ReplicatedLogService.Ledger
import Lib4.ReplicatedLogService.SpecFold

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicatedLogServiceRestriction

variable {Private Nonce : Type}

def toPos (n : LedgerLogService.Node) : AbstractReplicatedLogService.Node :=
  { exec := n.ledger.exec, held := n.held }

def posState (st : LedgerLogService.State Private) : AbstractReplicatedLogService.State Private :=
  { stable := st.stable, delay := st.delay, time := st.time, extra := st.extra,
    nodes := st.nodes.map (Option.map toPos) }

noncomputable def advanceOfL (wf : Runtime.Message → Bool)
    (pcall : LedgerLogService.PrivateCall Private) (st : LedgerLogService.State Private)
    (id : NodeID) (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ)
    (n : LedgerLogService.Node) : Option AbstractReplicatedLogService.Advance :=
  match evt with
  | .message _ _ =>
    some { stepped := (LedgerLogService.run wf st.extra.params.issuers
              st.extra.params.period n.ledger
              (LedgerLogService.recorded pcall st id evt chk)).1.exec,
           install := LedgerLogService.installOf wf pcall st id evt n chk }
  | _ => none

def CastsFoldAt (wf : Runtime.Message → Bool) (st : LedgerLogService.State Private) :
    Prop :=
  ∀ c, c ∈ st.extra.checkpoints → CastFold wf st.extra.log st.extra.params.issuers c

def NodeFold (wf : Runtime.Message → Bool) (st : LedgerLogService.State Private)
    (n : LedgerLogService.Node) : Prop :=
  ExecOk wf st.extra.log st.extra.params.issuers n.ledger ∧
  ∀ k, k ∈ n.held → k.1 < st.extra.params.issuers

theorem posState_honest (st : LedgerLogService.State Private) (id : NodeID)
    (n : AbstractReplicatedLogService.Node) :
    HonestNode (posState st).nodes id n ↔
      ∃ m, HonestNode st.nodes id m ∧ toPos m = n :=
  honestNode_map

theorem posState_honest_ex (st : LedgerLogService.State Private) (id : NodeID) :
    (∃ n, HonestNode (posState st).nodes id n) ↔ ∃ m, HonestNode st.nodes id m := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm, -⟩ := (posState_honest st id n).1 hn
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨toPos m, (posState_honest st id _).2 ⟨m, hm, rfl⟩⟩

theorem checkedAt_pos (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce) :
    AbstractReplicatedLogService.checkedAt (posState st) tr =
      AbstractReplicatedLogService.checkedAt st tr := by
  unfold AbstractReplicatedLogService.checkedAt
  rcases tr with ⟨_ | ⟨dest, ctx, l⟩, abs⟩
  · rfl
  · simp only [posState_honest_ex]

theorem checkedValsAt_pos (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce) :
    AbstractReplicatedLogService.checkedValsAt (posState st) tr =
      AbstractReplicatedLogService.checkedValsAt st tr := by
  unfold AbstractReplicatedLogService.checkedValsAt
  rcases tr with ⟨_ | ⟨dest, ctx, l⟩, abs⟩
  · rfl
  · simp only [posState_honest_ex]

theorem nextVouched_pos (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce) :
    AbstractReplicatedLogService.nextVouched (posState st) tr =
      AbstractReplicatedLogService.nextVouched st tr := by
  unfold AbstractReplicatedLogService.nextVouched
  rw [checkedAt_pos]
  rfl

theorem nextVouchedVals_pos (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce) :
    AbstractReplicatedLogService.nextVouchedVals (posState st) tr =
      AbstractReplicatedLogService.nextVouchedVals st tr := by
  unfold AbstractReplicatedLogService.nextVouchedVals
  rw [checkedValsAt_pos]
  rfl

theorem nextLog_pos (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce) :
    AbstractReplicatedLogService.nextLog (posState st) tr =
      AbstractReplicatedLogService.nextLog st tr := by
  unfold AbstractReplicatedLogService.nextLog
  rw [nextVouchedVals_pos]
  rfl

theorem contextStep_pos (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce) :
    AbstractReplicatedLogService.ContextStep (posState st) tr ↔
      AbstractReplicatedLogService.ContextStep st tr := by
  unfold AbstractReplicatedLogService.ContextStep
  rcases tr with ⟨_ | ⟨dest, ctx, l⟩, abs⟩
  · exact Iff.rfl
  · simp only [posState_honest_ex]
    exact Iff.rfl

theorem init_pos (st : LedgerLogService.State Private)
    (h : LedgerLogService.Init st) : AbstractReplicatedLogService.Init (posState st) := by
  obtain ⟨hn, h1, h2, h3, h4⟩ := h
  refine ⟨fun id n hn' => ?_, h1, h2, h3, h4⟩
  obtain ⟨m, hm, rfl⟩ := (posState_honest st id n).1 hn'
  rw [hn id m hm]
  rfl

theorem execute_low (wf : Runtime.Message → Bool) (size : Nat)
    (stop : SeqNum) : ∀ (b : Nat) (xn : ExecutionLedger.Ledger),
    (ExecutionLedger.execute wf size xn b stop).1.low = xn.low := by
  intro b
  induction b with
  | zero => intro xn; rw [execute_fst]; simp
  | succ b ih =>
    intro xn
    rw [execute_fst]
    split
    · rfl
    · simp only [Nat.add_sub_cancel]
      rw [ih]; exact (ExecutionLedger.executeOne_fields wf size xn).2.2.2.2

theorem recorded_inLog (pcall : LedgerLogService.PrivateCall Private)
    (st : LedgerLogService.State Private) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    let d := LedgerLogService.recorded pcall st id evt chk
    d.isSome = true → Dafny.IMap.Mem st.extra.log d.get!.1 ∧
      (st.extra.log d.get!.1).get! = d.get!.2 := by
  intro d hs
  simp only [d, LedgerLogService.recorded] at hs ⊢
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

theorem step_facts (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (period : SeqNum) (xn : ExecutionLedger.Ledger)
    (d : ExecutionLedger.Decision) (run : Bool) (h1 : ExecOk wf lg size xn)
    (h3 : d.isSome = true → Dafny.IMap.Mem lg d.get!.1 ∧ (lg d.get!.1).get! = d.get!.2) :
    let xl := (ExecutionLedger.step wf size period xn d run).1
    ExecOk wf lg size xl ∧ xn.exec ≤ xl.exec ∧ xl.low = xn.low ∧
      (run = false → xl.exec = xn.exec ∧ xl.cnts = xn.cnts) := by
  intro xl
  have hrefl : LogExtends lg lg := fun n h => ⟨h, rfl⟩
  obtain ⟨hok, -⟩ := stepOk wf lg lg size period xn d run h1 hrefl (fun h => h3 h.1)
  obtain ⟨hok0, -, he0, hl0, hc0, -⟩ := recordOk wf lg size xn d h1 (fun h => h3 h.1)
  refine ⟨hok, ?_, ?_, ?_⟩
  · simp only [xl, ExecutionLedger.step]
    cases run
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [he0]
    · simp only [↓reduceIte, ExecutionLedger.run]
      rw [← he0]
      exact (execute_ok wf lg size _ _ _ hok0).2.1
  · simp only [xl, ExecutionLedger.step]
    cases run
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hl0
    · simp only [↓reduceIte, ExecutionLedger.run]
      rw [execute_low]; exact hl0
  · intro hr
    subst hr
    simp only [xl, ExecutionLedger.step, Bool.false_eq_true, ↓reduceIte]
    exact ⟨he0, hc0⟩

theorem executeOne_cmds (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (xn : ExecutionLedger.Ledger) (h1 : ExecOk wf lg size xn)
    (h2 : xn.exec ∈ xn.log) :
    (ExecutionLedger.executeOne wf size xn).2.1 =
      AbstractReplicatedLogService.slotCmds wf lg size xn.exec := by
  obtain ⟨hlen, hlog, -, -, -, -, hcnt⟩ := h1
  obtain ⟨hm, hv⟩ := hlog _ h2
  unfold ExecutionLedger.executeOne AbstractReplicatedLogService.slotCmds
  simp only [hv, hm, ↓reduceIte]
  generalize (lg xn.exec).get! = v
  cases v with
  | none => rfl
  | some x =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.get!_some]
    exact (AbstractReplicatedLogService.executeBatch_tally wf size _
      { xn with exec := xn.exec + 1 } _ hlen hcnt).2

theorem execute_cmds (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (stop : SeqNum) : ∀ (b : Nat) (xn : ExecutionLedger.Ledger),
    ExecOk wf lg size xn →
    (ExecutionLedger.execute wf size xn b stop).2.1 =
      AbstractReplicatedLogService.cmdsOf wf lg size xn.exec
        (ExecutionLedger.execute wf size xn b stop).1.exec := by
  intro b
  induction b with
  | zero =>
    intro xn _
    rw [ExecutionLedger.execute]
    simp only [true_or, ↓reduceDIte]
    exact (AbstractReplicatedLogService.cmdsOf_nil wf lg size _ _ (le_refl _)).symm
  | succ b ih =>
    intro xn h
    rw [ExecutionLedger.execute]
    by_cases hx : xn.exec ∈ xn.log ∧ xn.exec < stop
    · have hc : ¬ (b + 1 = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop) := by
        rintro (h | h | h)
        · exact Nat.add_one_ne_zero b h
        · exact h hx.1
        · exact absurd hx.2 (not_lt.mpr h)
      rw [dite_eq_right hc]
      obtain ⟨h1', he1, -⟩ := executeOne_ok wf lg size xn h hx.1
      have hcs := executeOne_cmds wf lg size xn h hx.1
      have hge := (execute_ok wf lg size _ b stop h1').2.1
      have hrest := ih _ h1'
      generalize hE : ExecutionLedger.executeOne wf size xn = e at h1' he1 hcs hge hrest
      obtain ⟨xl1, cs1, ks1⟩ := e
      simp only [Nat.add_sub_cancel] at hge hrest ⊢
      simp only at he1 hcs
      rw [he1] at hrest hge
      rw [hrest, hcs]
      exact (AbstractReplicatedLogService.cmdsOf_cons wf lg size xn.exec _
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hge)).symm
    · have hc : b + 1 = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop := by
        rcases not_and_or.mp hx with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (not_lt.mp h))
      rw [dite_eq_left hc]
      exact (AbstractReplicatedLogService.cmdsOf_nil wf lg size _ _ (le_refl _)).symm

theorem step_cmds (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (period : SeqNum) (xn : ExecutionLedger.Ledger)
    (d : ExecutionLedger.Decision) (h1 : ExecOk wf lg size xn)
    (h3 : d.isSome = true → Dafny.IMap.Mem lg d.get!.1 ∧ (lg d.get!.1).get! = d.get!.2) :
    (ExecutionLedger.step wf size period xn d true).2.1 =
      AbstractReplicatedLogService.cmdsOf wf lg size xn.exec
        (ExecutionLedger.step wf size period xn d true).1.exec := by
  obtain ⟨hok0, -, he0, -⟩ := recordOk wf lg size xn d h1 (fun h => h3 h.1)
  simp only [ExecutionLedger.step, ↓reduceIte, ExecutionLedger.run]
  rw [← he0]
  exact execute_cmds wf lg size _ _ _ hok0

end ReplicatedLogServiceRestriction

namespace ReplicatedLogServiceRestriction

variable {Private Nonce : Type}

theorem advanceOfL_ok (wf : Runtime.Message → Bool)
    (pcall : LedgerLogService.PrivateCall Private) (st : LedgerLogService.State Private)
    (id : NodeID) (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ)
    (n : LedgerLogService.Node)
    (hn : ExecOk wf st.extra.log st.extra.params.issuers n.ledger)
    (hcf : CastsFoldAt wf st) (hsc : LedgerLogService.StableCast pcall st id evt n)
    (a : AbstractReplicatedLogService.Advance) (ha : advanceOfL wf pcall st id evt chk n = some a) :
    AbstractReplicatedLogService.AdvanceOk (posState st) (toPos n) a := by
  rcases evt with _ | _ | ⟨msg, sigs⟩
  · cases ha
  · cases ha
  simp only [advanceOfL, Option.some.injEq] at ha
  subst ha
  obtain ⟨hxl, hle, hlow, -⟩ := step_facts wf st.extra.log st.extra.params.issuers
    st.extra.params.period n.ledger
    (LedgerLogService.recorded pcall st id (.message msg sigs) chk) true hn
    (recorded_inLog pcall st id (.message msg sigs) chk)
  have hr : ∀ d, (LedgerLogService.run wf st.extra.params.issuers st.extra.params.period
      n.ledger d).1 = (ExecutionLedger.step wf st.extra.params.issuers
        st.extra.params.period n.ledger d true).1 := fun _ => rfl
  refine ⟨by rw [hr]; exact hle, fun k hk => hxl.2.2.2.2.2.1 k (by rw [← hr]; exact hk),
    fun c hc => ?_⟩
  simp only [LedgerLogService.installOf, hr] at hc
  revert hc
  cases hs : pcall.stable st.extra.priv id (.message msg sigs) chk with
  | none => intro hc; cases hc
  | some sv =>
    intro hc
    simp only at hc
    split at hc
    · next hgt =>
      have hcv : c = sv := (Option.some.inj hc).symm
      subst hcv
      have hlo : c.1 > n.ledger.low := by
        have := hn.2.2.2.1
        dsimp only [SeqNum] at *
        omega
      have hmem := hsc chk c hs hlo
      exact ⟨hgt.2, hmem, (hcf c hmem).2.1⟩
    · cases hc

theorem advancedAt_pos (wf : Runtime.Message → Bool)
    (pcall : LedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private)
    (st : LedgerLogService.State Private) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : LedgerLogService.Node)
    (hn : ExecOk wf st.extra.log st.extra.params.issuers n.ledger)
    (hcf : CastsFoldAt wf st) (hsc : LedgerLogService.StableCast pcall st id evt n)
    (hadv : pcallP.advance st.extra.priv id evt chk =
      advanceOfL wf pcall st id evt chk n) :
    AbstractReplicatedLogService.advancedAt pcallP (posState st) id evt chk (toPos n) =
      advanceOfL wf pcall st id evt chk n := by
  unfold AbstractReplicatedLogService.advancedAt
  rcases evt with _ | _ | ⟨msg, sigs⟩
  · rfl
  · rfl
  show (match pcallP.advance st.extra.priv id _ chk with
    | some a => if AbstractReplicatedLogService.AdvanceOk (posState st) (toPos n) a then some a
      else none
    | none => none) = _
  rw [hadv]
  cases ha : advanceOfL wf pcall st id (.message msg sigs) chk n with
  | none => rfl
  | some a =>
    simp only
    rw [ite_eq_left (advanceOfL_ok wf pcall st id _ chk n hn hcf hsc a ha)]

theorem step_ledgers (wf : Runtime.Message → Bool)
    (pcall : LedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : LedgerLogService.State Private) (dest : NodeID)
    (ctx : ReplicatedLogServiceAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractReplicatedLogService.ExtraTransition Private)
    (n : LedgerLogService.Node)
    (hn : ExecOk wf st.extra.log st.extra.params.issuers n.ledger)
    (hcf : CastsFoldAt wf st)
    (hsc : LedgerLogService.StableCast pcall st dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) n)
    (hadv : pcallP.advance st.extra.priv dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) ctx.checkRequest =
      advanceOfL wf pcall st dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        ctx.checkRequest n)
    (hT : ¬ (match (generalizing := false) l with | .timeout _ => True | _ => False)) :
    let tr : AbstractReplicatedLogService.Transition Private Nonce :=
      ⟨.local_ dest ctx l, abs⟩
    let xl := LedgerLogService.stepped wf pcall crypto st tr n
    let l2 := LedgerLogService.installed pcall crypto st tr xl
    let a := AbstractReplicatedLogService.advancedAt pcallP (posState st) dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
      ctx.checkRequest (toPos n)
    let I := st.extra.params.issuers
    ExecOk wf st.extra.log I xl ∧ ExecOk wf st.extra.log I l2 ∧
      xl.exec = AbstractReplicatedLogService.steppedOf a (toPos n) ∧
      l2.exec = AbstractReplicatedLogService.reachOf a (toPos n) ∧
      xl.low = n.ledger.low := by
  intro tr xl l2 a I
  have ha : a = advanceOfL wf pcall st dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
      ctx.checkRequest n :=
    advancedAt_pos wf pcall pcallP st dest _ ctx.checkRequest n hn hcf hsc hadv
  cases l with
  | timeout t => exact absurd trivial hT
  | interrupt =>
    have hxl : xl = (ExecutionLedger.step wf I st.extra.params.period n.ledger
        (LedgerLogService.recorded pcall st dest .interrupt ctx.checkRequest)
        false).1 := rfl
    have hl2 : l2 = xl := by
      show LedgerLogService.installed pcall crypto st tr xl = xl
      simp only [LedgerLogService.installed, tr]
      rcases pcall.stable st.extra.priv dest _ ctx.checkRequest with _ | sv <;> simp
    obtain ⟨hok, -, hlow, hf⟩ := step_facts wf st.extra.log I st.extra.params.period
      n.ledger _ false hn (recorded_inLog pcall st dest .interrupt ctx.checkRequest)
    rw [← hxl] at hok hlow hf
    have hna : a = none := by rw [ha]; rfl
    rw [hl2, hna]
    exact ⟨hok, hok, (hf rfl).1, (hf rfl).1, hlow⟩
  | message cr src msg presigs =>
    have hd : ∀ d, LedgerLogService.recorded pcall st dest
        (EnumeratedNetwork.transitionEvent crypto
          (.local_ dest ctx (.message cr src msg presigs))) ctx.checkRequest = d →
        xl = (ExecutionLedger.step wf I st.extra.params.period n.ledger d true).1 := by
      intro d e; rw [← e]; rfl
    have hxl := hd _ rfl
    obtain ⟨hok, hle, hlow, -⟩ := step_facts wf st.extra.log I st.extra.params.period
      n.ledger _ true hn (recorded_inLog pcall st dest _ ctx.checkRequest)
    rw [← hxl] at hok hle hlow
    have hav : a = some ⟨xl.exec, LedgerLogService.installOf wf pcall st dest
        (EnumeratedNetwork.transitionEvent crypto
          (.local_ dest ctx (.message cr src msg presigs))) n ctx.checkRequest⟩ := by
      rw [ha, hxl]
      rfl
    rw [hav]
    simp only [AbstractReplicatedLogService.steppedOf, AbstractReplicatedLogService.reachOf,
      AbstractReplicatedLogService.Advance.reach]
    have hio : LedgerLogService.installOf wf pcall st dest
        (EnumeratedNetwork.transitionEvent crypto
          (.local_ dest ctx (.message cr src msg presigs))) n ctx.checkRequest =
        match pcall.stable st.extra.priv dest (EnumeratedNetwork.transitionEvent crypto
          (.local_ dest ctx (.message cr src msg presigs))) ctx.checkRequest with
        | some sv => if sv.1 > xl.low ∧ sv.1 > xl.exec then some sv else none
        | none => none := by
      rw [hxl]
      rfl
    have hl2 : l2 = match pcall.stable st.extra.priv dest
          (EnumeratedNetwork.transitionEvent crypto
            (.local_ dest ctx (.message cr src msg presigs))) ctx.checkRequest with
        | some sv => if sv.1 > xl.low then ExecutionLedger.install xl sv.1 sv.2.1
          else xl
        | none => xl := by
      show LedgerLogService.installed pcall crypto st tr xl = _
      simp only [LedgerLogService.installed, tr, true_and]
      rfl
    rw [hio, hl2]
    cases hs : pcall.stable st.extra.priv dest (EnumeratedNetwork.transitionEvent crypto
        (.local_ dest ctx (.message cr src msg presigs))) ctx.checkRequest with
    | none => exact ⟨hok, hok, by trivial, by trivial, hlow⟩
    | some sv =>
      simp only
      by_cases hgt : sv.1 > xl.low
      · rw [ite_eq_left hgt]
        have hmem : sv ∈ st.extra.checkpoints :=
          hsc ctx.checkRequest sv hs (by rw [← hlow]; exact hgt)
        obtain ⟨hcl, hcb, hcc⟩ := hcf sv hmem
        obtain ⟨hok2, -, hex2, -⟩ := install_ok wf st.extra.log I xl sv.1 sv.2.1 hok
          hcl hcb (fold_size _ _ _ _) hcc
        refine ⟨hok, hok2, by trivial, ?_, hlow⟩
        rw [hex2]
        by_cases hx : sv.1 > xl.exec
        · rw [ite_eq_left hx, ite_eq_left ⟨hgt, hx⟩]
        · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.2)]
      · rw [ite_eq_right hgt, ite_eq_right (fun h => hgt h.1)]
        exact ⟨hok, hok, by trivial, by trivial, hlow⟩

theorem roomFor_pos (st : LedgerLogService.State Private) (n : LedgerLogService.Node)
    (xl : ExecutionLedger.Ledger) (c : NodeID → Counter) (k : CoreAPI.Key)
    (hc : ∀ src, src < st.extra.params.issuers → ExecutionLedger.expected xl src = c src)
    (hh : ∀ k, k ∈ n.held → k.1 < st.extra.params.issuers) :
    LedgerLogService.RoomFor st n xl k ↔
      AbstractReplicatedLogService.RoomFor (posState st) (toPos n) c k := by
  have hkept : n.held.filter (fun k => k.2 ≥ ExecutionLedger.expected xl k.1) =
      n.held.filter (fun k => k.2 ≥ c k.1) :=
    Finset.filter_congr (fun k hk => by rw [hc k.1 (hh k hk)])
  simp only [LedgerLogService.RoomFor, AbstractReplicatedLogService.RoomFor, hkept]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by rw [← hc _ h1]; exact h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by rw [hc _ h1]; exact h3, h4⟩

theorem mem_ite_singleton {P : Prop} [Decidable P] {k c : CoreAPI.Key}
    (h : k ∈ (if P then {c} else (∅ : Finset CoreAPI.Key))) : P ∧ k = c := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h; exact ⟨hP, Finset.mem_singleton.1 h⟩
  · rw [ite_eq_right hP] at h; simp at h

theorem ite_inst {α : Type} {P : Prop} (i j : Decidable P) (a b : α) :
    @ite α P i a b = @ite α P j a b := by
  cases Subsingleton.elim i j; rfl

theorem filter_congr_set {S T : Finset CoreAPI.Key} {p q : CoreAPI.Key → Prop}
    [DecidablePred p] [DecidablePred q] (hST : S = T) (h : ∀ k ∈ T, p k ↔ q k) :
    S.filter p = T.filter q := by
  subst hST; exact Finset.filter_congr h

theorem nextNodeLocal_pos (wf : Runtime.Message → Bool)
    (pcall : LedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : LedgerLogService.State Private) (dest : NodeID)
    (ctx : ReplicatedLogServiceAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractReplicatedLogService.ExtraTransition Private)
    (n : LedgerLogService.Node) (hn : NodeFold wf st n)
    (hcf : CastsFoldAt wf st)
    (hsc : LedgerLogService.StableCast pcall st dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) n)
    (hadv : pcallP.advance st.extra.priv dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) ctx.checkRequest =
      advanceOfL wf pcall st dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        ctx.checkRequest n) :
    let tr : AbstractReplicatedLogService.Transition Private Nonce :=
      ⟨.local_ dest ctx l, abs⟩
    toPos (LedgerLogService.nextNodeLocal wf pcall crypto st tr n) =
      AbstractReplicatedLogService.nextNodeLocal wf pcallP crypto (posState st) tr (toPos n) ∧
    ExecOk wf st.extra.log st.extra.params.issuers
      (LedgerLogService.nextNodeLocal wf pcall crypto st tr n).ledger := by
  intro tr
  by_cases hT : (match (generalizing := false) l with | .timeout _ => True | _ => False)
  · cases l with
    | timeout t => exact ⟨rfl, hn.1⟩
    | _ => exact hT.elim
  obtain ⟨hxl, hl2, hs, hr, -⟩ := step_ledgers wf pcall pcallP crypto st dest ctx l abs n
    hn.1 hcf hsc hadv hT
  have hcs : ∀ src, src < st.extra.params.issuers →
      ExecutionLedger.expected (LedgerLogService.stepped wf pcall crypto st tr n) src =
      AbstractReplicatedLogService.frontierAt wf (posState st) (AbstractReplicatedLogService.steppedOf
        (AbstractReplicatedLogService.advancedAt pcallP (posState st) dest
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) ctx.checkRequest
          (toPos n)) (toPos n)) src := by
    intro src hsrc
    rw [← hs]; exact hxl.2.2.2.2.2.2 src hsrc
  have hcr : ∀ src, src < st.extra.params.issuers →
      ExecutionLedger.expected (LedgerLogService.installed pcall crypto st tr
        (LedgerLogService.stepped wf pcall crypto st tr n)) src =
      AbstractReplicatedLogService.frontierAt wf (posState st) (AbstractReplicatedLogService.reachOf
        (AbstractReplicatedLogService.advancedAt pcallP (posState st) dest
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) ctx.checkRequest
          (toPos n)) (toPos n)) src := by
    intro src hsrc
    rw [← hr]; exact hl2.2.2.2.2.2.2 src hsrc
  have hroom := fun k => roomFor_pos st n _ _ k hcs hn.2
  have hkey : ∀ k, k ∈ n.held → k.1 < st.extra.params.issuers := hn.2
  cases l with
  | timeout t => exact absurd trivial hT
  | interrupt =>
    refine ⟨?_, hl2⟩
    simp only [LedgerLogService.nextNodeLocal, AbstractReplicatedLogService.nextNodeLocal, tr, toPos]
    simp only [toPos, tr] at hroom hcr
    congr 1
    · refine filter_congr_set ?_ (fun k hk => ?_)
      · rcases ctx.incoming () with _ | c
        · rfl
        · simp only [LedgerLogService.AdmitOk, AbstractReplicatedLogService.AdmitOk, hroom]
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
    refine ⟨?_, hl2⟩
    simp only [LedgerLogService.nextNodeLocal, AbstractReplicatedLogService.nextNodeLocal, tr, toPos]
    simp only [toPos, tr] at hroom hcr
    congr 1
    · refine filter_congr_set ?_ (fun k hk => ?_)
      · rcases abs.relayed with _ | k
        · rfl
        · simp only [LedgerLogService.RelayOk, AbstractReplicatedLogService.RelayOk, hroom]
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

def StepFacts (wf : Runtime.Message → Bool) (pcall : LedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l => ∀ n, HonestNode st.nodes dest n →
    NodeFold wf st n ∧
    LedgerLogService.StableCast pcall st dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) n ∧
    pcallP.advance st.extra.priv dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) ctx.checkRequest =
      advanceOfL wf pcall st dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        ctx.checkRequest n
  | .global _ => True

theorem cast_pos (wf : Runtime.Message → Bool)
    (pcall : LedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce)
    (hcf : CastsFoldAt wf st) (hf : StepFacts wf pcall pcallP crypto st tr) :
    AbstractReplicatedLogService.cast_ wf pcallP crypto (posState st) tr =
      LedgerLogService.cast_ wf pcall crypto st tr := by
  rcases tr with ⟨_ | ⟨dest, ctx, l⟩, abs⟩
  · rfl
  simp only [StepFacts] at hf
  unfold AbstractReplicatedLogService.cast_ LedgerLogService.cast_
  dsimp only
  by_cases hT : (match (generalizing := false) l with | .timeout _ => True | _ => False)
  · exact (ite_eq_left hT).trans (ite_eq_left hT).symm
  refine (ite_eq_right hT).trans (Eq.trans ?_ (ite_eq_right hT).symm)
  rw [show (posState st).nodes = st.nodes.map (Option.map toPos) from rfl, ifHonest_map]
  rcases hdn : st.nodes[dest]? with _ | _ | n
  · simp only [ifHonest, hdn]
  · simp only [ifHonest, hdn]
  simp only [ifHonest, hdn]
  obtain ⟨hn, hsc, hadv⟩ := hf n hdn
  obtain ⟨hxl, -, hs, -, hlow⟩ := step_ledgers wf pcall pcallP crypto st dest ctx l abs n
    hn.1 hcf hsc hadv hT
  rw [← hs]
  have hle := hn.1.2.2.2.1
  have hcnt : ExecutionLedger.counters (LedgerLogService.stepped wf pcall crypto st
      ⟨.local_ dest ctx l, abs⟩ n) st.extra.params.issuers =
      AbstractReplicatedLogService.counterList (AbstractReplicatedLogService.frontierAt wf
        (posState st) (LedgerLogService.stepped wf pcall crypto st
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
    refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
    rw [hlow]; dsimp only [SeqNum] at *; omega
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, -⟩
    exact ⟨h1, h2, h3⟩

theorem nextBase_pos (wf : Runtime.Message → Bool)
    (pcall : LedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce)
    (hcf : CastsFoldAt wf st) (hf : StepFacts wf pcall pcallP crypto st tr) :
    AbstractReplicatedLogService.nextBase wf pcallP crypto (posState st) tr =
      LedgerLogService.nextBase wf pcall crypto st tr := by
  unfold AbstractReplicatedLogService.nextBase LedgerLogService.nextBase
    AbstractReplicatedLogService.nextCheckpoints LedgerLogService.nextCheckpoints
  rw [nextLog_pos, nextVouched_pos, nextVouchedVals_pos,
    cast_pos wf pcall pcallP crypto st tr hcf hf]
  rfl

theorem nextNode_pos (wf : Runtime.Message → Bool)
    (pcall : LedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce) (id : NodeID)
    (n : LedgerLogService.Node) (hh : HonestNode st.nodes id n)
    (hcf : CastsFoldAt wf st) (hf : StepFacts wf pcall pcallP crypto st tr) :
    toPos (LedgerLogService.nextNode wf pcall crypto st tr id n) =
      AbstractReplicatedLogService.nextNode wf pcallP crypto (posState st) tr id (toPos n) := by
  rcases tr with ⟨_ | ⟨dest, ctx, l⟩, abs⟩
  · rfl
  simp only [LedgerLogService.nextNode, AbstractReplicatedLogService.nextNode]
  by_cases hd : dest = id
  · subst hd
    simp only [↓reduceIte]
    obtain ⟨hn, hsc, hadv⟩ := hf n hh
    exact (nextNodeLocal_pos wf pcall pcallP crypto st dest ctx l abs n hn hcf hsc hadv).1
  · simp only [hd, ↓reduceIte]

theorem queryValidHelper_pos (wf : Runtime.Message → Bool)
    (pcall : LedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private)
    (st : LedgerLogService.State Private) (id : NodeID) (evt : Event)
    (q : ReplicatedLogServiceAPI.Query) (n : LedgerLogService.Node)
    (hn : ExecOk wf st.extra.log st.extra.params.issuers n.ledger)
    (hcf : CastsFoldAt wf st)
    (hq : LedgerLogService.QueryValidHelper wf pcall st id evt q n)
    (hadv : ∀ chk, pcallP.advance st.extra.priv id evt chk =
      advanceOfL wf pcall st id evt chk n) :
    AbstractReplicatedLogService.QueryValidHelper wf pcallP (posState st) id evt q (toPos n) := by
  obtain ⟨hd, hi, hsc⟩ := hq
  refine ⟨fun chk => ?_, fun chk => ?_⟩
  · rw [advancedAt_pos wf pcall pcallP st id evt chk n hn hcf hsc (hadv chk), hd chk]
    rcases evt with _ | _ | ⟨msg, sigs⟩
    · rfl
    · rfl
    · simp only [advanceOfL]
      exact step_cmds wf st.extra.log st.extra.params.issuers st.extra.params.period
        n.ledger _ hn (recorded_inLog pcall st id _ chk)
  · rw [advancedAt_pos wf pcall pcallP st id evt chk n hn hcf hsc (hadv chk), hi chk]
    rcases evt with _ | _ | ⟨msg, sigs⟩
    · rfl
    · rfl
    · rfl

theorem frontier_pos (wf : Runtime.Message → Bool)
    (pcall : LedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce)
    (hfold : ∀ h n, HonestNode st.nodes h n → NodeFold wf st n)
    (hcf : CastsFoldAt wf st) (hf : StepFacts wf pcall pcallP crypto st tr) :
    (∀ h x, HonestNode st.nodes h x → ∀ src, src < st.extra.params.issuers →
      AbstractReplicatedLogService.frontierAt wf (posState st) (toPos x).exec src =
        ExecutionLedger.expected x.ledger src) ∧
    (∀ dest ctx l abs, tr = ⟨.local_ dest ctx l, abs⟩ →
      ∀ x, HonestNode st.nodes dest x → ∀ src, src < st.extra.params.issuers →
      AbstractReplicatedLogService.frontierAt wf (posState st)
        (AbstractReplicatedLogService.nextNodeLocal wf pcallP crypto (posState st) tr
          (toPos x)).exec src =
      ExecutionLedger.expected (LedgerLogService.nextNodeLocal wf pcall crypto st tr
        x).ledger src) := by
  refine ⟨fun h x hx src hs => ((hfold h x hx).1.2.2.2.2.2.2 src hs).symm, ?_⟩
  intro dest ctx l abs htr x hx src hs
  subst htr
  simp only [StepFacts] at hf
  obtain ⟨hn, hsc, hadv⟩ := hf x hx
  obtain ⟨heq, hok⟩ := nextNodeLocal_pos wf pcall pcallP crypto st dest ctx l abs x hn
    hcf hsc hadv
  rw [← heq]
  exact (hok.2.2.2.2.2.2 src hs).symm

theorem fair_pos_catch (wf : Runtime.Message → Bool)
    (pcall : LedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce) (h src : NodeID)
    (hfold : ∀ h n, HonestNode st.nodes h n → NodeFold wf st n)
    (hcf : CastsFoldAt wf st) (hf : StepFacts wf pcall pcallP crypto st tr)
    (x : LedgerLogService.Node) (hx : HonestNode st.nodes h x)
    (hk : ∃ k, (src, k) ∈ x.held)
    (hlag : ∃ m2 y, HonestNode st.nodes m2 y ∧
      AbstractReplicatedLogService.frontierAt wf (posState st) (toPos x).exec src <
        AbstractReplicatedLogService.frontierAt wf (posState st) (toPos y).exec src)
    (hconf : ReplicatedLogServiceAPI.ServiceConfigured st.extra.params.issuers st.extra.params)
    (hca : AbstractReplicatedLogService.CastsAgree st) (hstab : st.stable = true)
    (hfair : LedgerLogService.FairCatch wf pcall crypto h src st tr) :
    match tr.base with
    | .local_ dest _ (.message _ _ _ _) =>
      dest = h ∧
      AbstractReplicatedLogService.frontierAt wf (posState st) (toPos x).exec src <
        AbstractReplicatedLogService.frontierAt wf (posState st)
          (AbstractReplicatedLogService.nextNodeLocal wf pcallP crypto (posState st) tr
            (toPos x)).exec src
    | _ => False := by
  obtain ⟨hfr, hnext⟩ := frontier_pos wf pcall pcallP crypto st tr hfold hcf hf
  obtain ⟨k, hk⟩ := hk
  obtain ⟨m2, y, hy, hlt⟩ := hlag
  have hs : src < st.extra.params.issuers := (hfold h x hx).2 _ hk
  have := hfair x hx ⟨⟨x, hx, ⟨k, hk⟩, m2, y, hy, by
    rw [← hfr h x hx src hs, ← hfr m2 y hy src hs]; exact hlt⟩, hconf, hca, hstab⟩
  rcases tr with ⟨_ | ⟨dest, ctx, l⟩, abs⟩
  · exact this
  · cases l with
    | message a' b c d =>
      obtain ⟨rfl, hlt'⟩ := this
      refine ⟨rfl, ?_⟩
      rw [hnext dest ctx _ abs rfl x hx src hs, hfr dest x hx src hs]
      exact hlt'
    | _ => exact this

theorem fair_pos_deliver (wf : Runtime.Message → Bool)
    (pcall : LedgerLogService.PrivateCall Private)
    (pcallP : AbstractReplicatedLogService.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : LedgerLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce) (h src : NodeID)
    (hfold : ∀ h n, HonestNode st.nodes h n → NodeFold wf st n)
    (hcf : CastsFoldAt wf st) (hf : StepFacts wf pcall pcallP crypto st tr)
    (x : LedgerLogService.Node) (hx : HonestNode st.nodes h x)
    (hall : ∀ m y, HonestNode st.nodes m y →
      AbstractReplicatedLogService.frontierAt wf (posState st) (toPos y).exec src =
        AbstractReplicatedLogService.frontierAt wf (posState st) (toPos x).exec src ∧
      (src, AbstractReplicatedLogService.frontierAt wf (posState st) (toPos x).exec src)
        ∈ y.held)
    (hconf : ReplicatedLogServiceAPI.ServiceConfigured st.extra.params.issuers st.extra.params)
    (hca : AbstractReplicatedLogService.CastsAgree st) (hstab : st.stable = true)
    (hfair : LedgerLogService.FairDeliver wf pcall crypto src
      (AbstractReplicatedLogService.frontierAt wf (posState st) (toPos x).exec src) h
      st tr) :
    match tr.base with
    | .local_ dest _ (.message _ _ _ _) =>
      dest = h ∧
      AbstractReplicatedLogService.frontierAt wf (posState st) (toPos x).exec src <
        AbstractReplicatedLogService.frontierAt wf (posState st)
          (AbstractReplicatedLogService.nextNodeLocal wf pcallP crypto (posState st) tr
            (toPos x)).exec src
    | _ => False := by
  obtain ⟨hfr, hnext⟩ := frontier_pos wf pcall pcallP crypto st tr hfold hcf hf
  have hs : src < st.extra.params.issuers := (hfold h x hx).2 _ (hall h x hx).2
  have hall' : ∀ m y, HonestNode st.nodes m y →
      ExecutionLedger.expected y.ledger src =
        AbstractReplicatedLogService.frontierAt wf (posState st) (toPos x).exec src ∧
      (src, AbstractReplicatedLogService.frontierAt wf (posState st) (toPos x).exec src)
        ∈ y.held := by
    intro m y hy
    rw [← hfr m y hy src hs]
    exact hall m y hy
  have := hfair x hx ⟨⟨x, hx⟩, hall', hconf, hca, hstab⟩
  rcases tr with ⟨_ | ⟨dest, ctx, l⟩, abs⟩
  · exact this
  · cases l with
    | message a b c d =>
      obtain ⟨rfl, hlt⟩ := this
      refine ⟨rfl, ?_⟩
      rw [hnext dest ctx _ abs rfl x hx src hs]
      exact hlt
    | _ => exact this

end ReplicatedLogServiceRestriction
