import Lib4.CoreReq.Pieces

open Runtime (NodeID Time Event Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

def woke (node : CoreReqImplementation.Node) : CoreReqImplementation.Node :=
  { node with awake := true }

def pre3 (node : CoreReqImplementation.Node) (ctx : CoreReqAPI.Context)
    (now : Time) : CoreReqImplementation.Node :=
  let node0 := CoreReqImplementation.adopt node (ctx.newCertificate) now
  let node1 := CoreReqImplementation.release node0 (ctx.executed)
  let d := ctx.decided
  if d.isSome =
    true then CoreReqImplementation.unflight node1 d.get!.1
               d.get!.2 else node1

def preA (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) : CoreReqImplementation.Node :=
  let now := CoreReqRemoveNetwork.now node rt
  let node3 := pre3 (woke node) rt.ctx now
  match rt.evt with
  | .interrupt => CoreReqImplementation.admit_ codec node3 rt
  | _ =>
    CoreReqImplementation.learn codec
        (CoreReqImplementation.admit_ codec node3 rt) rt now

def preM (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) : CoreReqImplementation.Node :=
  CoreReqImplementation.raise (CoreReqImplementation.track
    (CoreReqImplementation.mark (preA codec node rt) (rt.ctx.proposed))
    (rt.ctx.entered) (rt.ctx.voting)) (rt.ctx.certified)

def postOf (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) : CoreReqImplementation.Node :=
  CoreReqImplementation.install (preM codec node rt) (rt.ctx.installed ())

noncomputable def otherTxs (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) : Finset Tx :=
  let node4 := preM codec node rt
  if node4.epoch > node.epoch then gossipTxs codec node4 else ∅

private theorem mc_track_proposed (M : CoreReqImplementation.Node)
    (e : Option (SeqNum × Nat)) (v : Option Nat) :
    (CoreReqImplementation.track M e v).pmarks = M.pmarks := by
  unfold CoreReqImplementation.track
  rcases e with _ | e <;> rcases v with _ | v <;>
    simp only [Option.isSome_none, Option.isSome_some,
                                             Bool.false_eq_true, ↓reduceIte,
      Bool.false_and, Bool.true_and] <;> split_ifs <;> rfl

private theorem mc_track_frame' (M : CoreReqImplementation.Node)
    (e : Option (SeqNum × Nat)) (v : Option Nat) :
    CoreReqImplementation.track M e v =
      { M with top := (CoreReqImplementation.track M e v).top,
               slots := (CoreReqImplementation.track M e v).slots,
               slots_gt := fun s hs =>
                 (CoreReqImplementation.track M e v).slots_gt s
                   (by rw [mc_track_proposed]; exact hs) } := by
  unfold CoreReqImplementation.track
  rcases e with _ | e <;> rcases v with _ | v <;>
    simp only [Option.isSome_none, Option.isSome_some,
                                             Bool.false_eq_true, ↓reduceIte,
      Bool.false_and, Bool.true_and] <;> split_ifs <;> rfl

theorem mark_frame (node : CoreReqImplementation.Node)
    (marks : List (SeqNum × Option Key)) :
    let n := CoreReqImplementation.mark node marks
    n =
      { node with pmarks := n.pmarks, pcount := n.pcount,
                  pcount_eq := n.pcount_eq, slots := n.slots,
                  slots_gt := n.slots_gt, inflight := n.inflight,
                  runs := n.runs, runs_ok := n.runs_ok } := by
  intro n
  generalize hn : n = n'
  subst n
  induction hk :
      marks.length using Nat.strong_induction_on generalizing marks node with
  | _ k ih =>
    rw [CoreReqImplementation.mark] at hn
    by_cases h : marks.length = 0
    · simp only [h, ↓reduceDIte] at hn
      subst hn; rfl
    · simp only [h, ↓reduceDIte] at hn
      have he := ih _ (by simp; omega) _ _ hn rfl
      conv_lhs => rw [he]
      split <;> rfl

theorem preM_frame (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    let nA := preA codec node rt
    let n := preM codec node rt
    n = { nA with pmarks := n.pmarks, pcount := n.pcount,
                   pcount_eq := n.pcount_eq, slots := n.slots,
                   slots_gt := n.slots_gt, inflight := n.inflight,
                  top := n.top, runs := n.runs, runs_ok := n.runs_ok,
                  wm := n.wm, wmcert := n.wmcert } := by
  have hm := mark_frame (preA codec node rt) (rt.ctx.proposed)
  dsimp only [preM] at hm ⊢
  rw [raise_frame, hm, mc_track_frame']

def hh (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    CoreReqImplementation.Node × TxBuf :=
  CoreReqImplementation.handleHelper codec node rt

theorem handle_other (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature)
    (h1 : match rt.evt with | .timeout _ => False | _ => True)
    {ρ : NodeID → Option NodeID} (h2 : NetSys ρ rt.sys) :
    let res := hh codec node rt
    res.1 = postOf codec node rt ∧
    res.2 = rt.env ∪ routed ρ (otherTxs codec node rt) := by
  intro res
  have hm : res = (postOf codec node rt,
      if (preM codec node rt).epoch > node.epoch then
        CoreReqImplementation.gossip codec (preM codec node rt) rt.sys rt.env
      else rt.env) := by
    rcases rt with ⟨sys, env, ctx, evt⟩
    rcases evt with _ | etime | _ <;> first | rfl | exact absurd h1 id
  rw [hm]
  refine ⟨rfl, ?_⟩
  dsimp only
  by_cases hg : (preM codec node rt).epoch > node.epoch
  · simp only [otherTxs, hg, ↓reduceIte, gossip_spec codec _ _ _ h2]
  · simp only [otherTxs, hg, ↓reduceIte, routed_empty, Finset.union_empty]

theorem relayTxs_same (codec : Codec.Bytes Message)
    (n : CoreReqImplementation.Node) (n' : CoreReqImplementation.Node)
    (expected : CoreAPI.ExpectedQ) (i : Nat)
    (h : n'.arrivals = n.arrivals ∧ n'.held = n.held ∧ n'.params = n.params ∧
      n'.epoch = n.epoch) :
    relayTxs codec n' expected i = relayTxs codec n expected i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  induction hn :
      n.arrivals.length - i using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    conv_lhs => rw [relayTxs]
    conv_rhs => rw [relayTxs]
    by_cases hi : i ≥ n.arrivals.length
    · simp [hi, h1]
    · have hi' : ¬ i ≥ n'.arrivals.length := by rw [h1]; exact hi
      simp only [hi, hi', ↓reduceDIte]
      rw [ih (k - 1) (by omega) (i + 1) (by omega)]
      simp only [relayLeader, relayMsg, h1, h2, h3, h4]
      rfl

def Idle (node : CoreReqImplementation.Node)
    (ctx : CoreReqAPI.Context) : Prop :=
  (!node.awake || CoreReqImplementation.idle node (ctx.peerQuiet ())
    (ctx.peerInitial ()) (ctx.behind)) = true

theorem interp_init (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) :
    (node = CoreReqImplementation.init node.params ↔
      interpretNodeHelper codec node = AbstractCoreReq.initNode) := by
  constructor
  · intro he
    rw [he]
    rfl
  · intro he
    simp only [interpretNodeHelper, AbstractCoreReq.initNode,
      AbstractCoreReq.Node.mk.injEq] at he
    obtain ⟨ht, hse, hh, ha, hin, hl, hal, hsi, hp, hep, hec,
      hsu, hto, hsl, haw, hwm, hwc⟩ := he
    rw [KeyMap.toMap_eq_empty_iff] at hh hin hsi
    rw [NatMap.toMap_eq_empty_iff] at hal
    rcases node with ⟨p, t, s, hd, ar, inf, ld, al, si, pr, pc, pce, ep,
                      ec, su, tp, sl, slg, aw, wm, wc, rn, rok⟩
    simp only [CoreReqImplementation.Node.arrivals_eq, List.reverse_eq_nil_iff,
      CoreReqImplementation.Node.proposed_eq,
      CoreReqImplementation.DescMarks.toFinset_eq_empty] at *
    subst_vars
    obtain rfl := SlotRuns.covered_none (fun s h => by simp at h) rok
    rfl

theorem initLike_iff (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) :
    CoreReqImplementation.initLike node = true ↔
      AbstractCoreReq.Initial (interpretNodeHelper codec node) := by
  simp only [CoreReqImplementation.initLike, CoreReqImplementation.init,
    Bool.and_eq_true, beq_iff_eq, and_assoc, AbstractCoreReq.Initial,
    interpretNodeHelper, AbstractCoreReq.initNode, AbstractCoreReq.Node.mk.injEq,
    true_and, KeyMap.toMap_eq_empty_iff, NatMap.toMap_eq_empty_iff,
    CoreReqImplementation.Node.arrivals_eq, List.reverse_eq_nil_iff,
    CoreReqImplementation.Node.proposed_eq, CoreReqImplementation.DescMarks.toFinset_empty,
    ByteArray.size_eq_zero_iff]

def timeoutEnv (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) (time : Time) : TxBuf :=
  let node1 := CoreReqImplementation.suspect node rt.ctx.expected time
  let due := node.sent + node.params.duration < time
  let env1 := rt.env
  let env2 := if due ∧ node1.epoch > 0 ∧ node1.held.size > 0 then
      CoreReqImplementation.gossip codec node1 rt.sys env1
    else env1
  if due then CoreReqImplementation.relayHeld codec node1 rt.sys env2
      rt.ctx.expected 0
    else env2

theorem handle_timeout_raw
    (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature)
    (h : match rt.evt with | .timeout _ => True | _ => False) :
    let res := hh codec node rt
    if Idle node rt.ctx then
      res = (node, rt.env)
    else
      match rt.evt with
      | .timeout etime =>
        let time := if etime > node.time then etime else node.time
        let due := node.sent + node.params.duration < time
        res = ({ CoreReqImplementation.suspect node
                  rt.ctx.expected time with
                 time := time, sent := if due then time else node.sent },
               timeoutEnv codec node rt time)
      | _ => True := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases evt with _ | etime | _
  · simp at h
  · dsimp only
    unfold hh CoreReqImplementation.handleHelper
    dsimp only
    by_cases hi : Idle node ctx
    · have hi' : (!node.awake || CoreReqImplementation.idle node
          (ctx.peerQuiet ()) (ctx.peerInitial ()) (ctx.behind)) = true :=
        hi
      simp only [hi, hi', ↓reduceIte]
    · have hi' : ¬ (!node.awake || CoreReqImplementation.idle node
          (ctx.peerQuiet ()) (ctx.peerInitial ()) (ctx.behind)) = true :=
        hi
      simp only [hi, hi', ↓reduceIte, Bool.false_eq_true]
      simp only [timeoutEnv, decide_eq_true_eq, Bool.and_eq_true, and_assoc]
  · simp at h

theorem timeoutEnv_spec (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) (time : Time) {ρ : NodeID → Option NodeID}
    (h : NetSys ρ rt.sys) (hρ : ∀ d, node.params.size ≤ d → ρ d = none) :
    timeoutEnv codec node rt time =
      rt.env ∪ routed ρ (timeoutTxs codec node rt.ctx time) := by
  have hS := suspect_fields node rt.ctx.expected time
  generalize hn1 : CoreReqImplementation.suspect node rt.ctx.expected time =
      node1 at hS
  have hg : gossipTxs codec node1 = gossipTxs codec node := by rw [hS]; rfl
  have hrl : relayTxs codec node1 rt.ctx.expected 0 =
      relayTxs codec node rt.ctx.expected 0 :=
    relayTxs_same codec node node1 _ 0 (by rw [hS]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have he : node1.epoch = node.epoch := by rw [hS]
  have hh : node1.held = node.held := by rw [hS]
  unfold timeoutEnv timeoutTxs
  simp only [hn1]
  by_cases hd : node.sent + node.params.duration < time
  · simp only [hd, true_and, ↓reduceIte, he, hh]
    rw [relay_spec _ _ _ _ _ _ h (fun d hd => hρ d (by rw [hS] at hd; exact hd)),
      hrl]
    split_ifs <;> simp only [gossip_spec _ _ _ _ h,
        hg, Finset.empty_union, routed_union, Finset.union_comm, Finset.union_left_comm]
  · simp [hd]

theorem handle_timeout (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature)
    (h1 : match rt.evt with | .timeout _ => True | _ => False)
    {ρ : NodeID → Option NodeID} (h2 : NetSys ρ rt.sys)
    (hρ : ∀ d, node.params.size ≤ d → ρ d = none) :
    let res := hh codec node rt
    if Idle node rt.ctx then
      res = (node, rt.env)
    else
      match rt.evt with
      | .timeout etime =>
        let time := if etime > node.time then etime else node.time
        let due := node.sent + node.params.duration < time
        res = ({ CoreReqImplementation.suspect node
                  rt.ctx.expected time with
                 time := time, sent := if due then time else node.sent },
               rt.env ∪ routed ρ (timeoutTxs codec node rt.ctx time))
      | _ => True := by
  have hr := handle_timeout_raw codec node rt h1
  intro res
  split
  next hi => simpa only [hi, ↓reduceIte] using hr
  next hi =>
    simp only [hi, ↓reduceIte] at hr
    split
    next etime he =>
      simp only [he] at hr
      dsimp only
      rw [← timeoutEnv_spec codec node rt _ h2 hρ]
      exact hr
    · trivial

theorem sameClient_trans {n1 n2 n3 : CoreReqImplementation.Node}
    (h1 : SameClient n1 n2) (h2 : SameClient n2 n3) : SameClient n1 n3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem pre3_same (node : CoreReqImplementation.Node)
    (ctx : CoreReqAPI.Context) (now : Time) :
    SameClient node (pre3 node ctx now) ∧ HeldSub node (pre3 node ctx now) := by
  unfold pre3
  have ha := interp_adopt CoreReqImplementation.leafCodec node (ctx.newCertificate) now
  have hr := interp_release CoreReqImplementation.leafCodec
    (CoreReqImplementation.adopt node (ctx.newCertificate) now)
    (ctx.executed)
  have h01 := mc_same_held_trans _ _ _ ⟨ha.2.1, ha.2.2.1⟩ hr.2
  dsimp only
  split
  · exact mc_same_held_trans _ _ _ h01 (interp_unflight CoreReqImplementation.leafCodec _ _ _).2
  · exact h01

theorem admit_time (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    (CoreReqImplementation.admit_ codec node rt).time = node.time := by
  unfold CoreReqImplementation.admit_
  generalize CoreReqImplementation.candidate codec node rt.evt rt.ctx.incoming
    rt.ctx.readRequest rt.ctx.expected rt.ctx.wellformed = c
  rcases c with _ | ⟨k, v, p⟩ <;> rfl

theorem preM_same (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    SameClient node (preM codec node rt) := by
  have hw : SameClient node (woke node) := ⟨rfl, rfl, rfl⟩
  have h3 := sameClient_trans hw (pre3_same (woke node) rt.ctx
    (now node rt)).1
  have hA : SameClient node (preA codec node rt) := by
    unfold preA
    dsimp only
    have hx := admit_shape codec (pre3 (woke node) rt.ctx (now node rt)) rt
    have hadm : SameClient node (CoreReqImplementation.admit_ codec
        (pre3 (woke node) rt.ctx (now node rt)) rt) :=
      sameClient_trans h3 ⟨hx.1, admit_time codec _ rt,
        admit_sent codec _ rt⟩
    split
    · exact hadm
    · exact sameClient_trans hadm (learn_fields codec _ rt _).2.2.2.1
  unfold preM
  exact sameClient_trans (sameClient_trans (sameClient_trans hA
    (interp_mark codec _ _).2.1) (interp_track codec _ _ _).2.1)
    (interp_raise codec _ _).2.1

theorem preM_awake (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    (preM codec node rt).awake = true := by
  have hF := preM_frame codec node rt
  dsimp only at hF
  rw [hF]
  show (preA codec node rt).awake = true
  have h3 : (pre3 (woke node) rt.ctx (now node rt)).awake = true := by
    unfold pre3
    dsimp only
    have hA : (CoreReqImplementation.adopt (woke node)
        (rt.ctx.newCertificate) (now node rt)).awake = true := by
      unfold CoreReqImplementation.adopt; split <;> rfl
    have hR := release_awake (CoreReqImplementation.adopt (woke node)
        (rt.ctx.newCertificate) (now node rt)) (rt.ctx.executed)
    split
    · show (CoreReqImplementation.release _ _).awake = true
      rw [hR, hA]
    · rw [hR, hA]
  have hAd : ∀ n, n.awake = true →
      (CoreReqImplementation.admit_ codec n rt).awake = true := by
    intro n hn
    unfold CoreReqImplementation.admit_
    generalize CoreReqImplementation.candidate codec n rt.evt rt.ctx.incoming
      rt.ctx.readRequest rt.ctx.expected rt.ctx.wellformed = c
    rcases c with _ | ⟨k, v, p⟩ <;> exact hn
  unfold preA
  dsimp only
  split
  · exact hAd _ h3
  · have hL : ∀ n (now : Time), n.awake = true →
        (CoreReqImplementation.learn codec n rt now).awake = true := by
      intro n now hn
      rcases mc_learn_cases codec n rt now with h | ⟨c, h⟩
      · rw [h]; exact hn
      · rw [h]; unfold CoreReqImplementation.adopt; split <;> exact hn
    exact hL _ _ (hAd _ h3)

theorem postOf_awake (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    (postOf codec node rt).awake = true := by
  unfold postOf
  rw [(install_fields _ _).2.2.2.2.2.2.2.1]
  exact preM_awake codec node rt

theorem preM_params (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    (preM codec node rt).params = node.params :=
  (preM_same codec node rt).1

theorem otherTxs_below (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    DestsBelow node.params.size (otherTxs codec node rt) := by
  unfold otherTxs
  refine destsBelow_ite _ (fun _ => ?_) (fun _ => destsBelow_empty _)
  unfold gossipTxs
  rw [preM_params]
  exact allTxs_below _ _

theorem handle_timeout_below
    (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature)
    (h1 : match rt.evt with | .timeout _ => True | _ => False) {n : Nat}
    (h2 : NetSys (below n) rt.sys) (hn : node.params.size = n) :
    let res := hh codec node rt
    if Idle node rt.ctx then
      res = (node, rt.env)
    else
      match rt.evt with
      | .timeout etime =>
        let time := if etime > node.time then etime else node.time
        let due := node.sent + node.params.duration < time
        res = ({ CoreReqImplementation.suspect node
                  rt.ctx.expected time with
                 time := time, sent := if due then time else node.sent },
               rt.env ∪ timeoutTxs codec node rt.ctx time)
      | _ => True := by
  subst hn
  have h := handle_timeout codec node rt h1 h2 (fun _ hd => below_ge hd)
  simp only [routed_timeoutTxs] at h
  exact h

theorem handle_other_below
    (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature)
    (h1 : match rt.evt with | .timeout _ => False | _ => True) {n : Nat}
    (h2 : NetSys (below n) rt.sys) (hn : node.params.size = n) :
    let res := hh codec node rt
    res.1 = postOf codec node rt ∧
    res.2 = rt.env ∪ otherTxs codec node rt := by
  subst hn
  have h := handle_other codec node rt h1 h2
  rw [routed_below _ _ (otherTxs_below codec node rt)] at h
  exact h

end CoreReqRemoveNetwork
