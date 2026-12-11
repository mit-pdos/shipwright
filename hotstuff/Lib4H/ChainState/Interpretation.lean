import Lib4H.ChainState.ChainNetwork
import Lib4H.ChainState.Safety
import Framework.Link.AbstractProof

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace ChainStateRemoveNetwork

def pcallOf (codec : Codec.Bytes ChainStateImplementation.Message) :
    AbstractChainState.PrivateCall :=
  { fetch := fun msg =>
      match codec.dec msg with
      | some (.fetch asker v) => some (asker, v)
      | _ => none,
    block := fun msg =>
      match codec.dec msg with
      | some (.block v b c) => some (v, b, c)
      | _ => none,
    commitCert := fun msg =>
      match codec.dec msg with
      | some (.commitCert c) => some c
      | _ => none }

def interpretNode (n : ChainStateImplementation.Node) :
    AbstractChainState.Node :=
  { time := n.time, curView := n.curView, entry := n.entry,
    commitEntries := n.commitEntries, prepareQC := n.prepareQC,
    lockedQC := n.lockedQC, store := n.store, certs := n.certs,
    commitQC := n.commitQC, frontier := n.frontier, fetching := n.fetching,
    target := n.target, decidedQC := n.decidedQC,
    pushed := n.pushed }

def interpretParams (params : List (Option ChainStateAPI.Parameters)) :
    ChainStateAPI.PublicParameters :=
  match params.find? Option.isSome with
  | some (some p) => p.toPublicParameters
  | _ => default

theorem learnQC_interpret (n : ChainStateImplementation.Node)
    (cv : AbstractChainState.QC) :
    interpretNode (ChainStateImplementation.learnQC n cv) =
      AbstractChainState.learnQC (interpretNode n) cv := by
  unfold ChainStateImplementation.learnQC AbstractChainState.learnQC
  cases HotStuffBlock.blockOfValue cv.2 <;> rfl

theorem learnLock_interpret (n : ChainStateImplementation.Node)
    (cv : AbstractChainState.QC) :
    interpretNode (ChainStateImplementation.learnLock n cv) =
      AbstractChainState.learnLock (interpretNode n) cv := by
  unfold ChainStateImplementation.learnLock AbstractChainState.learnLock
  rcases h : n.lockedQC with _ | ⟨l, lv⟩
  · simp only [interpretNode, h]
  · simp only [interpretNode, h]
    split_ifs <;> simp [h]

theorem learnCommit_interpret (n : ChainStateImplementation.Node)
    (cv : AbstractChainState.QC) :
    interpretNode (ChainStateImplementation.learnCommit n cv) =
      AbstractChainState.learnCommit (interpretNode n) cv := by
  unfold ChainStateImplementation.learnCommit AbstractChainState.learnCommit
  rcases h : n.commitQC with _ | ⟨c, cv'⟩
  · simp only [interpretNode, h]
  · simp only [interpretNode, h]
    split_ifs <;> simp [h]

theorem enter_interpret (n : ChainStateImplementation.Node)
    (wp : View × ViewProof) :
    interpretNode (ChainStateImplementation.enter n wp) =
      AbstractChainState.enter (interpretNode n) wp := by
  unfold ChainStateImplementation.enter AbstractChainState.enter
  by_cases h : wp.1 > n.curView
  · simp only [interpretNode, h, ↓reduceIte]
    rfl
  · simp only [interpretNode, h, ↓reduceIte]

theorem applyOpt_interpret {α : Type}
    {f : ChainStateImplementation.Node → α → ChainStateImplementation.Node}
    {g : AbstractChainState.Node → α → AbstractChainState.Node}
    (hfg : ∀ m x, interpretNode (f m x) = g (interpretNode m) x)
    (n : ChainStateImplementation.Node) (a : Option α) :
    interpretNode (ChainStateImplementation.applyOpt f n a) =
      AbstractChainState.applyOpt g (interpretNode n) a := by
  cases a <;> simp [ChainStateImplementation.applyOpt,
    AbstractChainState.applyOpt, hfg]

theorem applyCommitted_interpret (n : ChainStateImplementation.Node)
    (c : View × AbstractChainState.QC) :
    interpretNode (ChainStateImplementation.applyCommitted n c) =
      AbstractChainState.applyCommitted (interpretNode n) c := by
  unfold ChainStateImplementation.applyCommitted
    AbstractChainState.applyCommitted
  rw [learnCommit_interpret, learnLock_interpret, learnQC_interpret]

theorem applyLearned_interpret (n : ChainStateImplementation.Node)
    (c : View × AbstractChainState.QC) :
    interpretNode (ChainStateImplementation.applyLearned n c) =
      AbstractChainState.applyLearned (interpretNode n) c := by
  unfold ChainStateImplementation.applyLearned
    AbstractChainState.applyLearned
  rw [learnCommit_interpret, learnQC_interpret]

theorem applyContext_interpret (n : ChainStateImplementation.Node)
    (ctx : ChainStateAPI.Context) :
    interpretNode (ChainStateImplementation.applyContext n ctx) =
      AbstractChainState.applyContext (interpretNode n) ctx := by
  unfold ChainStateImplementation.applyContext AbstractChainState.applyContext
  rw [applyOpt_interpret enter_interpret, applyOpt_interpret learnQC_interpret,
    applyOpt_interpret applyCommitted_interpret,
    applyOpt_interpret (f := ChainStateImplementation.applyPrecommitted)
      (g := AbstractChainState.applyPrecommitted)
      (fun m c => by
        unfold ChainStateImplementation.applyPrecommitted
          AbstractChainState.applyPrecommitted
        rw [learnLock_interpret, learnQC_interpret]),
    applyOpt_interpret (f := ChainStateImplementation.applyPrepared)
      (g := AbstractChainState.applyPrepared)
      (fun m c => learnQC_interpret m c.2),
    applyOpt_interpret learnQC_interpret]

theorem heightViewFrom_eq (store : Dafny.Map View HotStuffBlock.Block)
    (v : View) (blk : HotStuffBlock.Block) (h : Nat) :
    ChainStateImplementation.heightViewFrom store v blk h =
      AbstractChainState.heightViewFrom store v blk h := by
  induction hn : blk.height using Nat.strong_induction_on generalizing v blk
    with
  | _ k ih =>
    rw [ChainStateImplementation.heightViewFrom,
      AbstractChainState.heightViewFrom]
    split_ifs <;> try rfl
    rcases hp : blk.parentView with _ | pv
    · rfl
    · dsimp only
      rcases hs : store.get? pv with _ | pb
      · rfl
      · dsimp only
        split_ifs with hh
        · exact ih pb.height (by omega) pv pb rfl
        · rfl

theorem missingFrom_eq (store : Dafny.Map View HotStuffBlock.Block)
    (blk : HotStuffBlock.Block) (target : Nat) :
    ChainStateImplementation.missingFrom store blk target =
      AbstractChainState.missingFrom store blk target := by
  induction hn : blk.height using Nat.strong_induction_on generalizing blk
    with
  | _ k ih =>
    rw [ChainStateImplementation.missingFrom,
      AbstractChainState.missingFrom]
    split_ifs <;> try rfl
    rcases hp : blk.parentView with _ | pv
    · rfl
    · dsimp only
      rcases hs : store.get? pv with _ | pb
      · rfl
      · dsimp only
        split_ifs with hh
        · exact ih pb.height (by omega) pb rfl
        · rfl

theorem missing_interpret (n : ChainStateImplementation.Node) :
    ChainStateImplementation.missing n =
      AbstractChainState.missing (interpretNode n) := by
  unfold ChainStateImplementation.missing AbstractChainState.missing
  simp only [interpretNode, missingFrom_eq]
  rcases n.target with _ | ⟨c, val⟩
  · rfl
  · dsimp only
    rcases HotStuffBlock.blockOfValue val with _ | b <;> rfl

theorem decidedAt_interpret (n : ChainStateImplementation.Node) :
    ChainStateImplementation.decidedAt n =
      AbstractChainState.decidedAt (interpretNode n) := by
  unfold ChainStateImplementation.decidedAt AbstractChainState.decidedAt
    ChainStateImplementation.heightView AbstractChainState.heightView
  simp only [interpretNode, heightViewFrom_eq]
  rcases n.decidedQC with _ | ⟨c, val⟩
  · rfl
  · dsimp only
    rcases HotStuffBlock.blockOfValue val with _ | b
    · rfl
    · dsimp only
      by_cases hle : n.frontier ≤ b.height
      · simp only [hle, ↓reduceIte]
        rcases AbstractChainState.heightViewFrom n.store c.view b n.frontier
          with _ | w
        · rfl
        · dsimp only
          rcases n.store.get? w with _ | b' <;> rfl
      · simp only [hle, ↓reduceIte]

theorem higherQC_interpret (a b : Option AbstractChainState.QC) :
    ChainStateImplementation.higherQC a b = AbstractChainState.higherQC a b := by
  rcases a with _ | ⟨t, _⟩ <;> rcases b with _ | ⟨c, _⟩ <;> rfl

theorem retargetOnce_interpret (n : ChainStateImplementation.Node) :
    interpretNode (ChainStateImplementation.retargetOnce n) =
      AbstractChainState.retargetOnce (interpretNode n) := by
  unfold ChainStateImplementation.retargetOnce AbstractChainState.retargetOnce
  rw [← missing_interpret]
  cases ChainStateImplementation.missing n with
  | some v => rfl
  | none =>
    dsimp only [interpretNode]
    rw [higherQC_interpret]
    rcases n.target with _ | t <;> rfl

theorem retarget_interpret (n : ChainStateImplementation.Node) :
    interpretNode (ChainStateImplementation.retarget n) =
      AbstractChainState.retarget (interpretNode n) := by
  unfold ChainStateImplementation.retarget AbstractChainState.retarget
  rw [retargetOnce_interpret, retargetOnce_interpret]

theorem retargetOnce_params (m : ChainStateImplementation.Node) :
    (ChainStateImplementation.retargetOnce m).params = m.params := by
  unfold ChainStateImplementation.retargetOnce; split <;> rfl

theorem retarget_params (m : ChainStateImplementation.Node) :
    (ChainStateImplementation.retarget m).params = m.params := by
  unfold ChainStateImplementation.retarget
  rw [retargetOnce_params, retargetOnce_params]

theorem nowDecidedOf_interpret (n : ChainStateImplementation.Node)
    (evt : Event) (committed : Option (View × AbstractChainState.QC)) :
    ChainStateImplementation.nowDecidedOf n evt committed =
      AbstractChainState.nowDecided (interpretNode n) evt committed := by
  unfold ChainStateImplementation.nowDecidedOf AbstractChainState.nowDecided
    ChainStateImplementation.applyDecisionInputs
  rw [decidedAt_interpret, applyOpt_interpret applyCommitted_interpret]
  cases evt <;> rfl

theorem interface_valid {LazySig : Type}
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (n : ChainStateImplementation.Node)
    (input : ProgramQuery.Input LazySig) :
    AbstractChainState.QueryValidHelper input.evt
      (ChainStateImplementation.interface codec n input)
      (interpretNode n) := by
  refine ⟨rfl, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl, rfl, ?_, ?_, rfl⟩
  · intro committed
    exact nowDecidedOf_interpret n input.evt committed
  · show (ChainStateImplementation.missing n).isSome = _
    rw [missing_interpret]

theorem interpretNode_init (p : ChainStateAPI.Parameters) :
    interpretNode (ChainStateImplementation.init p) =
      AbstractChainState.initNode := rfl

theorem empty_iff (n : ChainStateImplementation.Node) :
    ChainStateImplementation.empty n.params n = true ↔
      interpretNode n = AbstractChainState.initNode := by
  unfold ChainStateImplementation.empty
  constructor
  · intro h
    have := of_decide_eq_true (by simpa using h)
    rw [this]; rfl
  · intro h
    simp only [beq_iff_eq]
    obtain ⟨p, t, c, e, ce, pq, lq, s, cs, cq, f, fe, pu, tg, dq⟩ := n
    simp only [interpretNode, AbstractChainState.initNode,
      AbstractChainState.Node.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩ := h
    rfl

theorem learnPushed_interpret (m : ChainStateImplementation.Node)
    (ctx : ChainStateAPI.Context) (cert : ValueCertificate) :
    interpretNode (ChainStateImplementation.learnPushed m ctx cert) =
      AbstractChainState.applyOpt AbstractChainState.applyLearned
        (interpretNode m)
        (match ctx.checkCommit cert () with
         | some val =>
           if AbstractChainState.commitAbove (interpretNode m) cert then
             some (cert.view, cert, val) else none
         | none => none) := by
  unfold ChainStateImplementation.learnPushed
  rcases ctx.checkCommit cert () with _ | val
  · rfl
  · dsimp only
    have hca : ChainStateImplementation.commitAbove m cert =
        AbstractChainState.commitAbove (interpretNode m) cert := rfl
    rw [hca]
    cases AbstractChainState.commitAbove (interpretNode m) cert
    · rfl
    · exact applyLearned_interpret m _

theorem learnEntered_interpret (m : ChainStateImplementation.Node)
    (ctx : ChainStateAPI.Context) :
    interpretNode (ChainStateImplementation.learnEntered m ctx) =
      AbstractChainState.applyOpt AbstractChainState.applyLearned
        (interpretNode m) (AbstractChainState.acceptEntered ctx (interpretNode m)) := by
  unfold ChainStateImplementation.learnEntered AbstractChainState.acceptEntered
  rcases ctx.enteredCommit () with _ | cert
  · rfl
  · exact learnPushed_interpret m ctx cert

theorem ownMessage_pcallOf (codec : Codec.Bytes ChainStateImplementation.Message)
    (m : Runtime.Message) (s : List Runtime.Signature) :
    AbstractChainState.ownMessage (pcallOf codec) (.message m s) =
      (codec.dec m).isSome := by
  simp only [AbstractChainState.ownMessage, pcallOf]
  cases codec.dec m with
  | none => rfl
  | some x => cases x <;> rfl

theorem applyMessage_interpret {Env : Type}
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (m : ChainStateImplementation.Node)
    (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature)
    (msg : Runtime.Message) (sigs : List Runtime.Signature)
    (hevt : rt.evt = .message msg sigs) :
    interpretNode (ChainStateImplementation.applyMessage codec m rt).1 =
      AbstractChainState.applyOpt AbstractChainState.applyLearned
        (AbstractChainState.applyOpt AbstractChainState.learnQC (interpretNode m)
          (AbstractChainState.acceptBlock (pcallOf codec) rt.ctx rt.evt))
        (AbstractChainState.acceptCommit (pcallOf codec) rt.ctx (interpretNode m)
          rt.evt) := by
  unfold ChainStateImplementation.applyMessage AbstractChainState.acceptBlock
    AbstractChainState.acceptCommit
  rw [hevt]
  simp only [pcallOf]
  rcases codec.dec msg with _ | (⟨asker, v⟩ | ⟨v, b, cert⟩ | cert)
  · rfl
  · dsimp only
    split_ifs
    · split <;> rfl
    · rfl
  · dsimp only
    by_cases hv : cert.view = v
    · simp only [hv, ↓reduceIte]
      rcases rt.ctx.checkCertificate cert () with _ | val
      · rfl
      · dsimp only
        by_cases hbv : HotStuffBlock.blockOfValue val = some b
        · simp only [hbv, beq_self_eq_true, ↓reduceIte,
            AbstractChainState.applyOpt]
          exact learnQC_interpret m (cert, val)
        · have : (HotStuffBlock.blockOfValue val == some b) = false := by
            simpa using hbv
          simp only [this, hbv, Bool.false_eq_true, ↓reduceIte]
          rfl
    · simp only [hv, ↓reduceIte]
      rfl
  · dsimp only
    rw [learnPushed_interpret]
    rfl

theorem sendFetch_interpret {Env : Type}
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (m : ChainStateImplementation.Node)
    (sys : NodeRuntime.Procedures Env LazySignature) (env : Env) (time : Time) :
    interpretNode (ChainStateImplementation.sendFetch codec m sys env time).1 =
      match AbstractChainState.fetchDue m.params.duration (interpretNode m)
          time with
      | some v => { interpretNode m with fetching := some (v, time) }
      | none => interpretNode m := by
  unfold ChainStateImplementation.sendFetch AbstractChainState.fetchDue
  rw [missing_interpret]
  have hf : (interpretNode m).fetching = m.fetching := rfl
  rw [hf]
  rcases AbstractChainState.missing (interpretNode m) with _ | v
  · rfl
  · dsimp only
    rcases m.fetching with _ | ⟨v', t'⟩
    · rfl
    · dsimp only
      by_cases hd : ((v' != v) || decide (t' + m.params.duration < time)) =
          true
      · simp only [hd, ↓reduceIte]; rfl
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]

theorem sendFetch_params {Env : Type}
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (m : ChainStateImplementation.Node)
    (sys : NodeRuntime.Procedures Env LazySignature) (env : Env) (time : Time) :
    (ChainStateImplementation.sendFetch codec m sys env time).1.params.duration =
      m.params.duration := by
  unfold ChainStateImplementation.sendFetch
  repeat' split
  all_goals (first | rfl | (dsimp only; done) | (dsimp only; split <;> rfl))

theorem sendCommit_interpret {Env : Type}
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (m : ChainStateImplementation.Node)
    (sys : NodeRuntime.Procedures Env LazySignature) (env : Env) (time : Time) :
    interpretNode (ChainStateImplementation.sendCommit codec m sys env time).1 =
      match AbstractChainState.pushDue m.params.duration (interpretNode m)
          time with
      | some _ => { interpretNode m with pushed := some time }
      | none => interpretNode m := by
  unfold ChainStateImplementation.sendCommit AbstractChainState.pushDue
  rcases h : m.commitQC with _ | ⟨c, v⟩
  · simp only [interpretNode, h]
  · rcases hp : m.pushed with _ | t
    · simp only [interpretNode, h, hp]
      try rfl
    · by_cases hlt : t + m.params.duration < time
      · simp only [interpretNode, h, hp, hlt, decide_true, ↓reduceIte]
        try rfl
      · simp only [interpretNode, h, hp, hlt, decide_false, Bool.false_eq_true,
          ↓reduceIte]

theorem applyContext_params (n : ChainStateImplementation.Node)
    (ctx : ChainStateAPI.Context) :
    (ChainStateImplementation.applyContext n ctx).params = n.params := by
  have ho : ∀ {α : Type}
      {f : ChainStateImplementation.Node → α → ChainStateImplementation.Node},
      (∀ m x, (f m x).params = m.params) → ∀ m a,
      (ChainStateImplementation.applyOpt f m a).params = m.params := by
    intro α f hf m a
    cases a <;> simp [ChainStateImplementation.applyOpt, hf]
  have hq : ∀ m cv, (ChainStateImplementation.learnQC m cv).params =
      m.params := by
    intro m cv
    unfold ChainStateImplementation.learnQC
    cases HotStuffBlock.blockOfValue cv.2 <;> rfl
  have hl : ∀ m cv, (ChainStateImplementation.learnLock m cv).params =
      m.params := by
    intro m cv
    unfold ChainStateImplementation.learnLock
    rcases m.lockedQC with _ | ⟨l, lv⟩
    · rfl
    · dsimp only; split_ifs <;> rfl
  have hc : ∀ m cv, (ChainStateImplementation.learnCommit m cv).params =
      m.params := by
    intro m cv
    unfold ChainStateImplementation.learnCommit
    rcases m.commitQC with _ | ⟨l, lv⟩
    · rfl
    · dsimp only; split_ifs <;> rfl
  have he : ∀ m wp, (ChainStateImplementation.enter m wp).params =
      m.params := by
    intro m wp
    unfold ChainStateImplementation.enter
    split_ifs <;> rfl
  unfold ChainStateImplementation.applyContext
  rw [ho he, ho hq,
    ho (fun m c => by
      simp only [ChainStateImplementation.applyCommitted]; rw [hc, hl, hq]),
    ho (fun m c => by
      simp only [ChainStateImplementation.applyPrecommitted]; rw [hl, hq]),
    ho (fun m c => by
      simp only [ChainStateImplementation.applyPrepared]; rw [hq]),
    ho hq]

theorem handleHelper_interpret {Nonce Private Env : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : AbstractChainState.State Private)
    (tr : AbstractChainState.Transition Private Nonce)
    (n : ChainStateImplementation.Node)
    (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature)
    (dest : NodeID) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest rt.ctx l)
    (hevt : rt.evt = EnumeratedNetwork.transitionEvent crypto tr.base)
    (hclock : rt.sys.clock () = AbstractChainState.clockAt st dest)
    (hdur : st.extra.params.duration = n.params.duration)
    (htime : ∀ t, l = .timeout t → t ≤ st.time) :
    interpretNode (ChainStateImplementation.handleHelper codec n rt).1 =
      AbstractChainState.nextNodeLocal (pcallOf codec) crypto st tr
        (interpretNode n) := by
  have hctx : ∀ m t f, interpretNode
      { ChainStateImplementation.applyContext m rt.ctx with
        time := t, frontier := f } =
      { AbstractChainState.applyContext (interpretNode m) rt.ctx with
        time := t, frontier := f } := by
    intro m t f
    rw [← applyContext_interpret]
    rfl
  unfold AbstractChainState.nextNodeLocal
  rw [hb]
  rw [hb] at hevt
  dsimp only
  cases l with
  | interrupt =>
    simp only [EnumeratedNetwork.transitionEvent] at hevt
    unfold ChainStateImplementation.handleHelper
      ChainStateImplementation.handleStep
    rw [hevt]
    simp only [ChainStateImplementation.applyMessage, hclock, hevt]
    rw [retarget_interpret, learnEntered_interpret, hctx, nowDecidedOf_interpret]
    rfl
  | message created src msg presigs =>
    simp only [EnumeratedNetwork.transitionEvent] at hevt
    unfold ChainStateImplementation.handleHelper
      ChainStateImplementation.handleStep
    rw [hevt]
    simp only [hclock, EnumeratedNetwork.transitionEvent, ownMessage_pcallOf]
    cases hd : (codec.dec msg).isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [retarget_interpret, learnEntered_interpret, nowDecidedOf_interpret]
      rw [applyMessage_interpret codec _ rt msg _ hevt, hevt]
      congr 1
      iterate 5
        all_goals first | exact (hctx n _ _).trans rfl | congr 1 | skip
    · simp only [↓reduceIte]
      rw [retarget_interpret, nowDecidedOf_interpret]
      rw [applyMessage_interpret codec _ rt msg _ hevt, hevt]
      congr 1
      iterate 5
        all_goals first | exact (hctx n _ _).trans rfl | congr 1 | skip
  | timeout t =>
    have ht := htime t rfl
    simp only [EnumeratedNetwork.transitionEvent] at hevt
    unfold ChainStateImplementation.handleHelper
    rw [hevt]
    dsimp only
    by_cases he : interpretNode n = AbstractChainState.initNode
    · have : ChainStateImplementation.empty n.params n = true :=
        (empty_iff n).2 he
      simp only [this, ↓reduceIte, he, or_true]
    · have : ChainStateImplementation.empty n.params n = false := by
        cases h : ChainStateImplementation.empty n.params n
        · rfl
        · exact absurd ((empty_iff n).1 h) he
      have hgt : ¬ t > st.time := Nat.not_lt.mpr ht
      simp only [this, Bool.false_eq_true, ↓reduceIte, he, or_false, hgt]
      unfold ChainStateImplementation.handleStep
      rw [hevt]
      dsimp only
      have hnd : ChainStateImplementation.nowDecidedOf n (Event.timeout t)
          (rt.ctx.committed ()) = none := rfl
      have ham : ∀ m, ChainStateImplementation.applyMessage codec m rt =
          (m, rt.env) := by
        intro m
        unfold ChainStateImplementation.applyMessage
        rw [hevt]
      simp only [hnd, ham, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      have key : ∀ M : ChainStateImplementation.Node,
          interpretNode M = AbstractChainState.timeoutNode (interpretNode n)
            rt.ctx (if t > n.time then t else n.time) →
          M.params.duration = st.extra.params.duration →
          interpretNode (match ChainStateImplementation.sendFetch codec M rt.sys
              rt.env (if t > n.time then t else n.time) with
            | (node4, env2) => ChainStateImplementation.sendCommit codec node4
                rt.sys env2 (if t > n.time then t else n.time)).1 =
          match AbstractChainState.pushDue st.extra.params.duration
              (AbstractChainState.fetchedNode st.extra.params.duration
                (AbstractChainState.timeoutNode (interpretNode n) rt.ctx
                  (if t > n.time then t else n.time))
                (if t > n.time then t else n.time))
              (if t > n.time then t else n.time) with
          | some _ =>
            { AbstractChainState.fetchedNode st.extra.params.duration
                (AbstractChainState.timeoutNode (interpretNode n) rt.ctx
                  (if t > n.time then t else n.time))
                (if t > n.time then t else n.time) with
              pushed := some (if t > n.time then t else n.time) }
          | none => AbstractChainState.fetchedNode st.extra.params.duration
                (AbstractChainState.timeoutNode (interpretNode n) rt.ctx
                  (if t > n.time then t else n.time))
                (if t > n.time then t else n.time) := by
        intro M hM hd
        have h4 := sendFetch_interpret codec M rt.sys rt.env
          (if t > n.time then t else n.time)
        have hpar := sendFetch_params codec M rt.sys rt.env
          (if t > n.time then t else n.time)
        rw [hM, hd] at h4
        rw [hd] at hpar
        revert h4 hpar
        rcases ChainStateImplementation.sendFetch codec M rt.sys rt.env
          (if t > n.time then t else n.time) with ⟨a, b⟩
        intro h4 hpar
        dsimp only at h4 hpar ⊢
        rw [sendCommit_interpret, hpar, h4]
        unfold AbstractChainState.fetchedNode
        rfl
      refine key _ ((retarget_interpret _).trans ?_) ?_
      · have hf := AbstractChainState.applyContext_frontier
          (interpretNode n) rt.ctx
        unfold AbstractChainState.timeoutNode
        congr 1
        refine (hctx n _ _).trans ?_
        simp only [hf, ite_self, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte]
        rfl
      · rw [retarget_params]
        show (ChainStateImplementation.applyContext n rt.ctx).params.duration
          = _
        rw [applyContext_params, hdur]

structure Private where
  deriving Inhabited

noncomputable abbrev nextOf {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) :
    ChainNetwork.State :=
  EnumeratedNetwork.nextState crypto addr
    ((ChainStateImplementation.program).handle codec) st tr

def interpretClocks (st : ChainNetwork.State) : Dafny.Map NodeID Time :=
  st.sched.donet.filter (fun id => st.nodes[id]!.isSome)

noncomputable def earliest (pending : Finset EnumeratedNetwork.MessageEvent)
    (delay : Time) : Option Time :=
  if h : pending.Nonempty then
    some ((pending.image (·.created)).min' (h.image _) + delay)
  else
    none

noncomputable def pendingFetches
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (asker holder : NodeID) (view : View) :
    Finset EnumeratedNetwork.MessageEvent :=
  st.sched.pendingm.filter (fun e =>
    e.dest = holder ∧ e.src = asker ∧
      e.msg = codec.enc (.fetch asker view))

noncomputable def interpretFetchreach
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (k : NodeID × NodeID × View) : Option Time :=
  if st.nodes[k.1]!.isSome = true ∧ st.nodes[k.2.1]!.isSome = true then
    earliest (pendingFetches codec st k.1 k.2.1 k.2.2) st.sched.delay
  else
    none

noncomputable def pendingBlocks
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State)
    (k : NodeID × View × HotStuffBlock.Block × ValueCertificate) :
    Finset EnumeratedNetwork.MessageEvent :=
  st.sched.pendingm.filter (fun e =>
    e.dest = k.1 ∧ st.nodes[e.src]!.isSome = true ∧
      e.msg = codec.enc (.block k.2.1 k.2.2.1 k.2.2.2))

noncomputable def interpretBlockreach
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State)
    (k : NodeID × View × HotStuffBlock.Block × ValueCertificate) :
    Option Time :=
  if st.nodes[k.1]!.isSome = true then
    earliest (pendingBlocks codec st k) st.sched.delay
  else
    none

noncomputable def pendingCommits
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (k : NodeID × ValueCertificate) :
    Finset EnumeratedNetwork.MessageEvent :=
  st.sched.pendingm.filter (fun e =>
    e.dest = k.1 ∧ st.nodes[e.src]!.isSome = true ∧
      e.msg = codec.enc (.commitCert k.2))

noncomputable def interpretCommitreach
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (k : NodeID × ValueCertificate) :
    Option Time :=
  if st.nodes[k.1]!.isSome = true then
    earliest (pendingCommits codec st k) st.sched.delay
  else
    none

noncomputable def interpretExtra
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) : AbstractChainState.ExtraState Private :=
  { params := interpretParams cparams,
    priv := {},
    clocks := interpretClocks st,
    fetchreach := interpretFetchreach codec st,
    blockreach := interpretBlockreach codec st,
    commitreach := interpretCommitreach codec st }

def interpretNodeAt (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (id : NodeID)
    (n : ChainStateImplementation.Node) : AbstractChainState.Node :=
  interpretNode n

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) :
    AbstractChainState.ExtraTransition Private :=
  { priv := {},
    fetchreach := interpretFetchreach codec (nextOf crypto addr codec st tr),
    blockreach := interpretBlockreach codec (nextOf crypto addr codec st tr),
    commitreach := interpretCommitreach codec (nextOf crypto addr codec st tr) }

def NodeInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (id : NodeID)
    (n : ChainStateImplementation.Node) : Prop :=
  n.params.toPublicParameters = interpretParams cparams ∧
  n.params.size = st.nodes.length ∧
  n.params.id = id ∧
  n.params.dir.dir = (crypto.directory addr) ∧
  n.time ≤ st.sched.time ∧
  (∀ v t, n.fetching = some (v, t) → t ≤ n.time) ∧
  AbstractChainState.Inv (fun _ => True) (fun _ => True) (fun _ => True)
    (interpretNode n)

def NodesInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) : Prop :=
  ∀ id n, HonestNode st.nodes id n → NodeInvar crypto addr cparams st id n

def ClockInvar (st : ChainNetwork.State) : Prop :=
  ∀ id (h : id ∈ st.sched.donet), st.sched.donet.get id h ≤ st.sched.time

def PendingInvar (st : ChainNetwork.State) : Prop :=
  ∀ evt ∈ st.sched.pendingm, st.sched.stable = true ∧
    evt.created ≤ st.sched.time ∧
    (evt.dest < st.nodes.length →
      st.sched.time ≤ evt.created + st.sched.delay + 1)

def Invar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) : Prop :=
  NodesInvar crypto addr cparams st ∧ ClockInvar st ∧ PendingInvar st

noncomputable def refinementOf {Nonce Prefix : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (pfx0 : Prefix) (less : Order.T Prefix)
    (measure : Cryptosystem Nonce →
      Codec.Bytes ChainStateImplementation.Message →
      List (Option ChainStateAPI.Parameters) → AbstractChainState.Task →
      ChainNetwork.State → Prefix × EnumeratedNetwork.Task) :
    AbstractChainState.Route Private ChainStateAPI.Parameters
      ChainStateImplementation.Node ChainStateImplementation.Message Nonce
      Prefix :=
  { pfx0 := pfx0,
    Less := less,
    refst := interpretExtra,
    refn := interpretNodeAt,
    reftr := fun _ => interpretTransition crypto addr,
    measure := measure,
    Invar := Invar crypto addr }

end ChainStateRemoveNetwork
