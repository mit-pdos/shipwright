import Lib4.Pbft3.CoreReqImplementation

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewProof)
open CoreReqImplementation
open Classical

namespace CoreReqSettle

theorem applyAll_nil (n : Node) : applyAll [] n = n := rfl

theorem applyAll_cons (p : Pending) (ps : List Pending) (n : Node) :
    applyAll (p :: ps) n = applyAll ps (applyP n p) := rfl

theorem applyAll_append (ps qs : List Pending) (n : Node) :
    applyAll (ps ++ qs) n = applyAll qs (applyAll ps n) := by
  simp [applyAll, List.foldl_append]

theorem applyAll_inv {α : Type} (f : Node → α) (hf : ∀ n p, f (insertP n p) = f n)
    (ps : List Pending) (n : Node) : f (applyAll ps n) = f n := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih =>
    rw [applyAll_cons, ih]
    unfold applyP
    split
    · exact hf n p
    · rfl

theorem applyAll_comm (g : Node → Node) (ps : List Pending)
    (hg : ∀ n, ∀ p ∈ ps, insertP (g n) p = g (insertP n p)) (n : Node) :
    applyAll ps (g n) = g (applyAll ps n) := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih =>
    rw [applyAll_cons, applyAll_cons]
    have : applyP (g n) p = g (applyP n p) := by
      unfold applyP
      split
      · exact hg n p (List.mem_cons_self ..)
      · rfl
    rw [this]
    exact ih (fun n q hq => hg n q (List.mem_cons_of_mem _ hq)) _

theorem settle_params (d : NodeD) : (settle d).params = d.core.params :=
  applyAll_inv (·.params) (fun _ _ => rfl) _ _
theorem settle_time (d : NodeD) : (settle d).time = d.core.time :=
  applyAll_inv (·.time) (fun _ _ => rfl) _ _
theorem settle_sent (d : NodeD) : (settle d).sent = d.core.sent :=
  applyAll_inv (·.sent) (fun _ _ => rfl) _ _
theorem settle_epoch (d : NodeD) : (settle d).epoch = d.core.epoch :=
  applyAll_inv (·.epoch) (fun _ _ => rfl) _ _
theorem settle_ecert (d : NodeD) : (settle d).ecert = d.core.ecert :=
  applyAll_inv (·.ecert) (fun _ _ => rfl) _ _
theorem settle_suspected (d : NodeD) : (settle d).suspected = d.core.suspected :=
  applyAll_inv (·.suspected) (fun _ _ => rfl) _ _
theorem settle_top (d : NodeD) : (settle d).top = d.core.top :=
  applyAll_inv (·.top) (fun _ _ => rfl) _ _
theorem settle_slots (d : NodeD) : (settle d).slots = d.core.slots :=
  applyAll_inv (·.slots) (fun _ _ => rfl) _ _
theorem settle_proposed (d : NodeD) : (settle d).proposed = d.core.proposed :=
  applyAll_inv (·.proposed) (fun _ _ => rfl) _ _
theorem settle_pmarks (d : NodeD) : (settle d).pmarks = d.core.pmarks :=
  applyAll_inv (·.pmarks) (fun _ _ => rfl) _ _
theorem settle_pcount (d : NodeD) : (settle d).pcount = d.core.pcount :=
  applyAll_inv (·.pcount) (fun _ _ => rfl) _ _
theorem settle_runs (d : NodeD) : (settle d).runs = d.core.runs :=
  applyAll_inv (·.runs) (fun _ _ => rfl) _ _
theorem settle_wm (d : NodeD) : (settle d).wm = d.core.wm :=
  applyAll_inv (·.wm) (fun _ _ => rfl) _ _
theorem settle_wmcert (d : NodeD) : (settle d).wmcert = d.core.wmcert :=
  applyAll_inv (·.wmcert) (fun _ _ => rfl) _ _

theorem settle_nil (n : Node) (h : PendIdx.Agrees {} []) :
    settle ⟨n, [], {}, h⟩ = n := rfl

theorem contains_insertP (n : Node) (p : Pending) (k : Key) :
    (insertP n p).held.contains k = (n.held.contains k || k == p.key) := by
  simp only [insertP, KeyMap.contains_eq_decide, KeyMap.mem_insert]
  by_cases h : k = p.key <;> simp [h]

theorem contains_applyAll (ps : List Pending) (n : Node) (k : Key) :
    (applyAll ps n).held.contains k =
      (n.held.contains k || ps.any (fun p => p.key == k && p.ok.force ())) := by
  induction ps generalizing n with
  | nil => simp [applyAll_nil]
  | cons p ps ih =>
    rw [applyAll_cons, ih]
    unfold applyP
    split
    · next h =>
      rw [contains_insertP]
      simp only [List.any_cons, h, Bool.and_true]
      by_cases hk : k = p.key
      · subst hk; simp
      · have : (p.key == k) = false := by simp [Ne.symm hk]
        have h' : (k == p.key) = false := by simp [hk]
        simp [this, h']
    · next h =>
      simp only [List.any_cons, Bool.eq_false_iff.2 h, Bool.and_false,
        Bool.false_or]

theorem mem_applyAll_of_mem (ps : List Pending) (n : Node) (k : Key)
    (h : k ∈ n.held) : k ∈ (applyAll ps n).held := by
  rw [KeyMap.mem_iff_contains, contains_applyAll]
  rw [KeyMap.mem_iff_contains] at h
  simp [h]

theorem not_mem_applyAll (ps : List Pending) (n : Node) (k : Key)
    (h : k ∉ n.held) (hp : pendHas ps k = false) : k ∉ (applyAll ps n).held := by
  rw [KeyMap.mem_iff_contains, contains_applyAll]
  rw [KeyMap.mem_iff_contains] at h
  simp only [pendHas, List.any_eq_false, beq_iff_eq] at hp
  simp only [Bool.not_eq_true] at h
  simp only [h, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    not_exists, not_and]
  intro p hp' he
  exact absurd he (hp p hp')

theorem load_applyAll (ps : List Pending) (n : Node) :
    n.load ≤ (applyAll ps n).load ∧ (applyAll ps n).load ≤ n.load + ps.length := by
  induction ps generalizing n with
  | nil => simp [applyAll_nil]
  | cons p ps ih =>
    rw [applyAll_cons]
    have h := ih (applyP n p)
    have h1 : n.load ≤ (applyP n p).load ∧ (applyP n p).load ≤ n.load + 1 := by
      unfold applyP; split <;> simp [insertP]
    simp only [List.length_cons]
    omega

theorem allocation_insertP (n : Node) (p : Pending) (src : NodeID) :
    allocation (insertP n p) src =
      if src = p.key.1 then allocation n src + 1 else allocation n src := by
  simp only [allocation, insertP, NatMap.getD_insert]
  split
  · next h => subst h; rfl
  · rfl

theorem allocation_applyAll (ps : List Pending) (n : Node) (src : NodeID) :
    allocation n src ≤ allocation (applyAll ps n) src ∧
      allocation (applyAll ps n) src ≤ allocation n src + pendOf ps src := by
  induction ps generalizing n with
  | nil => simp [applyAll_nil, pendOf]
  | cons p ps ih =>
    rw [applyAll_cons]
    have h := ih (applyP n p)
    have h1 : allocation n src ≤ allocation (applyP n p) src ∧
        allocation (applyP n p) src ≤
          allocation n src + (if p.key.1 == src then 1 else 0) := by
      unfold applyP
      split
      · rw [allocation_insertP]
        by_cases hs : src = p.key.1
        · subst hs; simp
        · have : (p.key.1 == src) = false := by simp [Ne.symm hs]
          simp [hs, this]
      · simp
    have hc : pendOf (p :: ps) src = (if p.key.1 == src then 1 else 0) +
        pendOf ps src := by
      simp only [pendOf, List.countP_cons]
      split <;> omega
    rw [hc]
    omega

def AdmitTests (n : Node) (expected : CoreAPI.ExpectedQ)
    (wf : Runtime.Message → Bool) (c : CoreAPI.Candidate) : Prop :=
  c.key.1 < n.params.issuers ∧ c.key ∉ n.held ∧ expected c.key.1 ≤ c.key.2 ∧
    wf (ClientValueCodec.decode c.val).pay = true ∧ n.load < n.params.capacity ∧
    allocation n c.key.1 < n.params.allotment

theorem admits_eq (n : Node) (expected : CoreAPI.ExpectedQ)
    (wf : Runtime.Message → Bool) (c : CoreAPI.Candidate) :
    admits n expected wf c =
      if AdmitTests n expected wf c ∧ c.ok.force () = true then
        some (c.key, c.val, c.proof) else none := by
  unfold admits AdmitTests
  by_cases h1 : n.params.issuers ≤ c.key.1
  · rw [ite_eq_left h1, ite_eq_right]; intro h; exact absurd h1 (Nat.not_le.mpr h.1.1)
  rw [ite_eq_right h1]
  by_cases h2 : c.key ∈ n.held
  · rw [ite_eq_left h2, ite_eq_right]; intro h; exact h.1.2.1 h2
  rw [ite_eq_right h2]
  by_cases h3 : c.key.2 < expected c.key.1
  · rw [ite_eq_left h3, ite_eq_right]; intro h; exact absurd h.1.2.2.1 (Nat.not_le.mpr h3)
  rw [ite_eq_right h3]
  by_cases h4 : wf (ClientValueCodec.decode c.val).pay = true
  · rw [ite_eq_right (by simp [h4])]
    by_cases h5 : n.params.capacity ≤ n.load
    · rw [ite_eq_left h5, ite_eq_right]; intro h; exact absurd h5 (Nat.not_le.mpr h.1.2.2.2.2.1)
    rw [ite_eq_right h5]
    by_cases h6 : n.params.allotment ≤ allocation n c.key.1
    · rw [ite_eq_left h6, ite_eq_right]; intro h; exact absurd h6 (Nat.not_le.mpr h.1.2.2.2.2.2)
    rw [ite_eq_right h6]
    by_cases h7 : c.ok.force () = true
    · rw [ite_eq_right (by simp [h7]), ite_eq_left]
      exact ⟨⟨Nat.not_le.mp h1, h2, Nat.not_lt.mp h3, h4, Nat.not_le.mp h5, Nat.not_le.mp h6⟩, h7⟩
    · rw [ite_eq_left (by simpa using h7), ite_eq_right]; intro h; exact h7 h.2
  · rw [ite_eq_left (by simpa using h4), ite_eq_right]; intro h; exact h4 h.1.2.2.2.1

theorem classify_eq (n : Node) (ps : List Pending) (expected : CoreAPI.ExpectedQ)
    (wf : Runtime.Message → Bool) (c : CoreAPI.Candidate) :
    classify n ps expected wf c =
      if AdmitTests n expected wf c then
        (if pendHas ps c.key = false ∧ n.load + ps.length < n.params.capacity ∧
            allocation n c.key.1 + pendOf ps c.key.1 < n.params.allotment
          then Adm.defer else Adm.slow)
      else Adm.reject := by
  unfold classify AdmitTests
  by_cases h1 : n.params.issuers ≤ c.key.1
  · rw [ite_eq_left h1, ite_eq_right]; intro h; exact absurd h1 (Nat.not_le.mpr h.1)
  rw [ite_eq_right h1]
  by_cases h2 : c.key ∈ n.held
  · rw [ite_eq_left h2, ite_eq_right]; intro h; exact h.2.1 h2
  rw [ite_eq_right h2]
  by_cases h3 : c.key.2 < expected c.key.1
  · rw [ite_eq_left h3, ite_eq_right]; intro h; exact absurd h.2.2.1 (Nat.not_le.mpr h3)
  rw [ite_eq_right h3]
  by_cases h4 : wf (ClientValueCodec.decode c.val).pay = true
  · rw [ite_eq_right (by simp [h4])]
    by_cases h5 : n.params.capacity ≤ n.load
    · rw [ite_eq_left h5, ite_eq_right]; intro h; exact absurd h5 (Nat.not_le.mpr h.2.2.2.2.1)
    rw [ite_eq_right h5]
    by_cases h6 : n.params.allotment ≤ allocation n c.key.1
    · rw [ite_eq_left h6, ite_eq_right]; intro h; exact absurd h6 (Nat.not_le.mpr h.2.2.2.2.2)
    rw [ite_eq_right h6, ite_eq_left (show c.key.1 < n.params.issuers ∧ c.key ∉ n.held ∧
        expected c.key.1 ≤ c.key.2 ∧ wf (ClientValueCodec.decode c.val).pay = true ∧
        n.load < n.params.capacity ∧ allocation n c.key.1 < n.params.allotment from
      ⟨Nat.not_le.mp h1, h2, Nat.not_lt.mp h3, h4, Nat.not_le.mp h5, Nat.not_le.mp h6⟩)]
    by_cases h7 : pendHas ps c.key = false ∧ n.load + ps.length < n.params.capacity ∧
        allocation n c.key.1 + pendOf ps c.key.1 < n.params.allotment
    · rw [ite_eq_left h7, ite_eq_right]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
      refine ⟨⟨by simp [h7.1], Nat.not_le.mpr h7.2.1⟩, Nat.not_le.mpr h7.2.2⟩
    · rw [ite_eq_right h7, ite_eq_left]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_cases h8 : pendHas ps c.key = false
      · by_cases h9 : n.load + ps.length < n.params.capacity
        · right; exact Nat.not_lt.mp (fun h => h7 ⟨h8, h9, h⟩)
        · left; right; exact Nat.not_lt.mp h9
      · left; left; simpa using h8
  · rw [ite_eq_left (by simpa using h4), ite_eq_right]; intro h; exact h4 h.2.2.2.1

theorem admits_settle_reject (d : NodeD) (expected : CoreAPI.ExpectedQ)
    (wf : Runtime.Message → Bool) (c : CoreAPI.Candidate)
    (h : classify d.core d.pend expected wf c = .reject) :
    admits (settle d) expected wf c = none := by
  rw [admits_eq, ite_eq_right]
  rw [classify_eq] at h
  split at h
  · split at h <;> simp at h
  · next hn =>
    rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩
    apply hn
    have hl := (load_applyAll d.pend d.core).1
    have ha := (allocation_applyAll d.pend d.core c.key.1).1
    rw [settle_params] at h1 h5 h6
    exact ⟨h1, fun hm => h2 (mem_applyAll_of_mem _ _ _ hm), h3, h4,
      Nat.lt_of_le_of_lt hl h5, Nat.lt_of_le_of_lt ha h6⟩

theorem admits_settle_defer (d : NodeD) (expected : CoreAPI.ExpectedQ)
    (wf : Runtime.Message → Bool) (c : CoreAPI.Candidate)
    (h : classify d.core d.pend expected wf c = .defer) :
    admits (settle d) expected wf c =
      if c.ok.force () = true then some (c.key, c.val, c.proof) else none := by
  rw [classify_eq] at h
  split at h
  · next ht =>
    split at h
    · next hp =>
      rw [admits_eq]
      have hl := load_applyAll d.pend d.core
      have ha := allocation_applyAll d.pend d.core c.key.1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht
      have hT : AdmitTests (settle d) expected wf c := by
        refine ⟨by rw [settle_params]; exact h1,
          not_mem_applyAll _ _ _ h2 hp.1, h3, h4, ?_, ?_⟩
        · rw [settle_params]; exact Nat.lt_of_le_of_lt hl.2 hp.2.1
        · rw [settle_params]; exact Nat.lt_of_le_of_lt ha.2 hp.2.2
      by_cases hk : c.ok.force () = true
      · rw [ite_eq_left ⟨hT, hk⟩, ite_eq_left hk]
      · rw [ite_eq_right (fun h => hk h.2), ite_eq_right hk]
    · simp at h
  · simp at h

theorem settle_admitD {Env LazySig : Type} (codec : Codec.Bytes Message)
    (d : NodeD) (rt : NodeRuntime.Input Env CoreReqAPI.Context LazySig) :
    settle (admitD codec d rt) = admit_ codec (settle d) rt := by
  unfold admitD admit_ candidate
  cases hof : offered codec rt.evt rt.ctx.incoming rt.ctx.readRequest with
  | none => rfl
  | some c =>
    simp only [classifyIdx_eq d.pidx_ok]
    have hc0 := classify_reverse d.core d.rpend rt.ctx.expected rt.ctx.wellformed c
    rw [← NodeD.pend_eq] at hc0
    rw [← hc0]
    cases hc : classify d.core d.pend rt.ctx.expected rt.ctx.wellformed c with
    | reject => simp only [admits_settle_reject d _ _ c hc]
    | slow => rfl
    | defer =>
      simp only [admits_settle_defer d _ _ c hc]
      show applyAll (List.reverse (_ :: d.rpend)) d.core = _
      rw [List.reverse_cons, ← NodeD.pend_eq]
      show applyAll (d.pend ++ [_]) d.core = _
      rw [applyAll_append]
      simp only [applyAll_cons, applyAll_nil, applyP]
      by_cases hk : c.ok.force () = true
      · simp only [hk, ↓reduceIte]
        simp only [insertP]
        rw [← settle_time d]
        rfl
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        rfl

theorem awakeD_core (d : NodeD) :
    (awakeD d).core = { d.core with awake := true } := rfl

theorem settle_awakeD (d : NodeD) :
    settle (awakeD d) = { settle d with awake := true } :=
  applyAll_comm (fun n => { n with awake := true }) d.pend (fun _ _ _ => rfl) d.core

theorem insertP_track (n : Node) (p : Pending) (e : Option (SeqNum × Nat))
    (v : Option Nat) : insertP (track n e v) p = track (insertP n p) e v := by
  cases e <;> cases v <;>
    simp only [track, insertP, Option.isSome_none, Option.isSome_some,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> simp only [*, ↓reduceIte, allocation, Bool.false_eq_true] <;> rfl

theorem settle_trackD (d : NodeD) (e : Option (SeqNum × Nat)) (v : Option Nat) :
    settle (trackD d e v) = track (settle d) e v :=
  applyAll_comm (fun n => track n e v) d.pend (fun n p _ => insertP_track n p e v)
    d.core

theorem insertP_raise (n : Node) (p : Pending) (c : Option (SeqNum × Runtime.Message)) :
    insertP (raise n c) p = raise (insertP n p) c := by
  rcases c with _ | ⟨k, cert⟩
  · rfl
  · by_cases h : k > n.wm
    · simp only [raise, insertP, h, ↓reduceIte]; rfl
    · simp only [raise, insertP, h, ↓reduceIte]

theorem settle_raiseD (d : NodeD) (c : Option (SeqNum × Runtime.Message)) :
    settle (raiseD d c) = raise (settle d) c :=
  applyAll_comm (fun n => raise n c) d.pend (fun n p _ => insertP_raise n p c) d.core

theorem insertP_mark (p : Pending) : ∀ (marks : List (SeqNum × Option Key))
    (n : Node), (∀ m ∈ marks, m.2 ≠ some p.key) →
    insertP (mark n marks) p = mark (insertP n p) marks
  | [], n, _ => by
    conv_lhs => rw [mark]
    conv_rhs => rw [mark]
    simp
  | (slot, okey) :: rest, n, h => by
    conv_lhs => rw [mark]
    conv_rhs => rw [mark]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    rw [insertP_mark p rest _ (fun m hm => h m (List.mem_cons_of_mem _ hm))]
    congr 1
    have hk : okey ≠ some p.key := h _ (List.mem_cons_self ..)
    have hc : ∀ (x : Node), okey.isSome = true →
        (insertP x p).held.contains okey.get! = x.held.contains okey.get! := by
      intro x hs
      rw [contains_insertP]
      have : (okey.get! == p.key) = false := by
        cases okey with
        | none => simp at hs
        | some k => simp only [Option.get!_some]; simpa using fun e => hk (by rw [e])
      rw [this, Bool.or_false]
    by_cases hs : okey.isSome = true
    · simp only [hs, Bool.true_and, hc _ hs]
      split <;> rfl
    · simp only [Bool.eq_false_iff.2 hs, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      rfl

theorem settle_markD (d : NodeD) (marks : List (SeqNum × Option Key)) :
    settle (markD d marks) = mark (settle d) marks := by
  unfold markD
  split
  · rfl
  · next h =>
    show applyAll d.pend (mark d.core marks) = mark (applyAll d.pend d.core) marks
    apply applyAll_comm (fun n => mark n marks)
    intro n p hp
    apply insertP_mark
    intro m hm he
    apply h
    rw [marksPendingIdx_eq d.pidx_ok, show d.rpend = d.pend.reverse by simp [NodeD.pend_eq], marksPending_reverse]
    unfold marksPending
    have hne : d.pend.isEmpty = false := by
      cases hq : d.pend with
      | nil => rw [hq] at hp; simp at hp
      | cons _ _ => rfl
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
    refine ⟨m, hm, ?_⟩
    rw [he]
    simp only [pendHas, List.any_eq_true, beq_iff_eq]
    exact ⟨p, hp, rfl⟩

theorem adopt_none (n : Node) (now : Time) : adopt n none now = n := by
  simp [adopt]

theorem settle_adoptD (d : NodeD) (cert : Option (Nat × ViewProof)) (now : Time) :
    settle (adoptD d cert now) = adopt (settle d) cert now := by
  unfold adoptD
  split
  · rfl
  · next h =>
    cases cert with
    | none => rw [adopt_none]
    | some _ => simp at h

theorem release_nil (n : Node) : release n [] = n := by
  rw [release]; simp

theorem settle_releaseD (d : NodeD) (keys : List Key) :
    settle (releaseD d keys) = release (settle d) keys := by
  unfold releaseD
  split
  · next h =>
    cases keys with
    | nil => rw [release_nil]
    | cons _ _ => simp at h
  · rfl

theorem settle_unflightD (d : NodeD) (dc : Option (SeqNum × List Key)) :
    settle (unflightD d dc) =
      if dc.isSome then unflight (settle d) dc.get!.1 dc.get!.2 else settle d := by
  unfold unflightD
  split <;> rfl

theorem settle_installD (d : NodeD) (inst : Option (SeqNum × CoreAPI.ExpectedQ)) :
    settle (installD d inst) = install (settle d) inst := by
  unfold installD
  split
  · rfl
  · next h =>
    cases inst with
    | none => rfl
    | some _ => simp at h

theorem learn_of_not {Env LazySig : Type} (codec : Codec.Bytes Message) (n : Node)
    (rt : NodeRuntime.Input Env CoreReqAPI.Context LazySig) (now : Time)
    (h : isEpochCert codec rt.evt = false) : learn codec n rt now = n := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  cases evt with
  | message m sg =>
    simp only [isEpochCert] at h
    simp only [learn]
    cases hd : codec.dec m with
    | none => rfl
    | some msg =>
      rw [hd] at h
      cases msg with
      | epochCert _ _ => simp at h
      | relay _ => rfl
  | interrupt => rfl
  | timeout _ => rfl

theorem settle_learnD {Env LazySig : Type} (codec : Codec.Bytes Message) (d : NodeD)
    (rt : NodeRuntime.Input Env CoreReqAPI.Context LazySig) (now : Time) :
    settle (learnD codec d rt now) = learn codec (settle d) rt now := by
  unfold learnD
  split
  · rfl
  · next h => exact (learn_of_not codec _ rt now (Bool.eq_false_iff.2 h)).symm

theorem gossip_settle {Env LazySig : Type} (codec : Codec.Bytes Message) (d : NodeD)
    (sys : NodeRuntime.Procedures Env LazySig) (env : Env) :
    gossip codec (settle d) sys env = gossip codec d.core sys env := by
  simp only [gossip, settle_epoch, settle_ecert, settle_params]

theorem handleHelperD_settle {Env LazySig : Type} (codec : Codec.Bytes Message)
    (d : NodeD) (rt : NodeRuntime.Input Env CoreReqAPI.Context LazySig) :
    (handleHelperD codec d rt).2 = (handleHelper codec (settle d) rt).2 ∧
      settle (handleHelperD codec d rt).1 = (handleHelper codec (settle d) rt).1 := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  cases evt with
  | timeout t => exact ⟨rfl, rfl⟩
  | interrupt =>
    simp only [handleHelperD, handleHelper]
    have e4 : ∀ x : NodeD, x.core.epoch = (settle x).epoch :=
      fun x => (settle_epoch x).symm
    rw [e4 (raiseD _ _), e4 (awakeD d), ← gossip_settle]
    simp only [settle_installD, settle_raiseD, settle_trackD, settle_markD, settle_admitD,
      settle_unflightD, settle_releaseD, settle_adoptD, settle_awakeD,
      settle_time, awakeD_core]
    exact ⟨rfl, rfl⟩
  | message m sg =>
    simp only [handleHelperD, handleHelper]
    have e4 : ∀ x : NodeD, x.core.epoch = (settle x).epoch :=
      fun x => (settle_epoch x).symm
    rw [e4 (raiseD _ _), e4 (awakeD d), ← gossip_settle]
    simp only [settle_installD, settle_raiseD, settle_trackD, settle_markD, settle_learnD,
      settle_admitD, settle_unflightD, settle_releaseD, settle_adoptD,
      settle_awakeD, settle_time, awakeD_core]
    exact ⟨rfl, rfl⟩

theorem holdsD_settle (d : NodeD) : holdsD d = holds (settle d) := by
  funext k
  simp only [holdsD_eq, holds, settle, contains_applyAll, NodeD.pend_eq, List.any_reverse]

theorem interfaceHelperD_settle {LazySig : Type} (codec : Codec.Bytes Message)
    (d : NodeD) (input : NodeRuntime.QueryInput LazySig) :
    interfaceHelperD codec d input = interfaceHelper codec (settle d) input := by
  simp only [interfaceHelperD, interfaceHelper, holdsD_settle]
  have hp := settle_params d
  congr 1 <;> funext x <;>
    simp [CoreReqImplementation.epoch, eCert, CoreReqImplementation.suspected,
      CoreReqImplementation.top, CoreReqImplementation.slots,
      CoreReqImplementation.leads, CoreReqImplementation.woken, wokenAt,
      CoreReqImplementation.pending, CoreReqImplementation.self,
      CoreReqImplementation.ppspeculate, CoreReqImplementation.maxBatch,
      settle_epoch, settle_ecert, settle_suspected,
      settle_top, settle_slots, settle_pmarks, settle_time, settle_sent,
      settle_runs, CoreReqImplementation.wm, CoreReqImplementation.wmCert, settle_wm,
      settle_wmcert, hp]

theorem handleD_settle {Env LazySig : Type} (codec : Codec.Bytes Message)
    (d : NodeD) (rt : Runtime.Input Env CoreReqAPI.Context LazySig) :
    (handleD codec d rt).2 = (handle codec (settle d) rt).2 ∧
      settle (handleD codec d rt).1 = (handle codec (settle d) rt).1 := by
  have := handleHelperD_settle codec d (rt.atNodes d.core.params.dir)
  simp only [handleD, handle, settle_params]
  exact this

theorem interfaceD_settle {LazySig : Type} (codec : Codec.Bytes Message)
    (d : NodeD) (input : ProgramQuery.Input LazySig) :
    interfaceD codec d input = interface codec (settle d) input := by
  simp only [interfaceD, interface, settle_params, interfaceHelperD_settle]

end CoreReqSettle
