import ABC.Lemmas
import ABC.AC.Implementation

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)

namespace Async.ACRemoveNetwork

abbrev Node := ACImplementation.Node

abbrev Message := ACImplementation.Message

abbrev AInput :=
  Async.Runtime.Input Network.Buffer ACAPI.Context LazySignature

abbrev PInput :=
  Async.NodeRuntime.Input Network.Buffer ACAPI.Context LazySignature

abbrev ninp (n : Node) (i : AInput) : PInput :=
  i.atNodes n.params.dir

def handler (codec : Codec.Bytes Message) :
    Async.Runtime.Handler Node Network.Buffer ACAPI.Context LazySignature :=
  ACImplementation.handle codec

def subTx (codec : Codec.Bytes Message) (dir : Runtime.Directory.Indexed)
    (id : NodeID) (v : ByteArray) (d : NodeID) : Network.Transmission :=
  { dest := dir.address! d, msg := codec.enc (.submit id v),
    sigs := [.sig (codec.enc (.submit id v)), .share (codec.enc (.target v))] }

def lightTx (codec : Codec.Bytes Message) (dir : Runtime.Directory.Indexed)
    (v ts : ByteArray) (d : NodeID) : Network.Transmission :=
  { dest := dir.address! d, msg := codec.enc (.light v ts), sigs := [] }

def wakeTx (codec : Codec.Bytes Message) (dir : Runtime.Directory.Indexed)
    (id : NodeID) : Network.Transmission :=
  { dest := dir.address! id, msg := codec.enc .wake, sigs := [] }

def fullTx (codec : Codec.Bytes Message) (dir : Runtime.Directory.Indexed)
    (v : ByteArray) (cert : List (NodeID × ByteArray)) (d : NodeID) :
    Network.Transmission :=
  { dest := dir.address! d, msg := codec.enc (.full v cert), sigs := [] }

def subNode (node : Node) (ctx : ACAPI.Context) : Node :=
  match node.submitted, ctx.submit () with
  | none, some v => { node with submitted := some v }
  | _, _ => node

def subBuf (codec : Codec.Bytes Message) (node : Node) (ctx : ACAPI.Context) :
    Network.Buffer :=
  match node.submitted, ctx.submit () with
  | none, some v =>
    (Finset.range node.params.size).image
      (subTx codec node.params.dir node.params.id v)
  | _, _ => ∅

def msgNode (codec : Codec.Bytes Message) (pre node : Node) (rt : PInput) :
    Node :=
  match rt.evt with
  | .message emsg esigs =>
    ACImplementation.handleMessage codec pre node rt emsg esigs
  | _ => node

def ConfCond (node : Node) (v : ByteArray) : Prop :=
  node.submitted = some v ∧ node.confirmed = none ∧
    ABCCommon.quorum node.params.size ≤ ACImplementation.count node.submits v

def confNode (codec : Codec.Bytes Message) (node : Node) (rt : PInput) : Node :=
  match node.submitted with
  | some v =>
    if node.confirmed.isNone && decide (ABCCommon.quorum node.params.size ≤
          ACImplementation.count node.submits v) then
      match rt.sys.threshold.combine (codec.enc (.target v))
          (ACImplementation.sharesOf node.submits v) with
      | some _ => { node with confirmed := some v, light := some v }
      | none => { node with confirmed := some v }
    else
      node
  | none => node

def confBuf (codec : Codec.Bytes Message) (node : Node) (rt : PInput) :
    Network.Buffer :=
  match node.submitted with
  | some v =>
    if node.confirmed.isNone && decide (ABCCommon.quorum node.params.size ≤
          ACImplementation.count node.submits v) then
      (match rt.sys.threshold.combine (codec.enc (.target v))
          (ACImplementation.sharesOf node.submits v) with
      | some ts =>
        (Finset.range node.params.size).image
            (lightTx codec node.params.dir v ts)
      | none => ∅) ∪
        ABCLemmas.sendTo node.params.dir node.params.id (codec.enc .wake) []
    else
      ∅
  | none => ∅

def alarmNode (node : Node) : Node :=
  match node.confirmed with
  | some v =>
    if node.alarmed.isNone && node.lights.any (fun l => l.1 != v) then
      { node with alarmed := some v }
    else
      node
  | none => node

def alarmBuf (codec : Codec.Bytes Message) (node : Node) : Network.Buffer :=
  match node.confirmed with
  | some v =>
    if node.alarmed.isNone && node.lights.any (fun l => l.1 != v) then
      (Finset.range node.params.size).image (fullTx codec node.params.dir v
          (ACImplementation.certOf node.submits v))
    else
      ∅
  | none => ∅

def node1 (n : Node) (i : AInput) : Node := subNode n i.ctx

def node2 (codec : Codec.Bytes Message) (n : Node) (i : AInput) : Node :=
  msgNode codec n (node1 n i) (ninp n i)

def node3 (codec : Codec.Bytes Message) (n : Node) (i : AInput) : Node :=
  confNode codec (node2 codec n i) (ninp n i)

def node4 (codec : Codec.Bytes Message) (n : Node) (i : AInput) : Node :=
  alarmNode (node3 codec n i)

theorem submitFirst_fst (codec : Codec.Bytes Message) (node : Node)
    (rt : PInput) :
    (ACImplementation.submitFirst codec node rt).1 = subNode node rt.ctx := by
  unfold ACImplementation.submitFirst subNode
  cases hs : node.submitted <;> cases hc : rt.ctx.submit () <;> rfl

theorem confirmIfQuorum_fst (codec : Codec.Bytes Message) (node : Node)
    (rt : PInput) (env : Network.Buffer) :
    (ACImplementation.confirmIfQuorum codec node rt env).1 =
      confNode codec node rt := by
  unfold ACImplementation.confirmIfQuorum confNode
  cases hs : node.submitted with
  | none => rfl
  | some v =>
    simp only
    split_ifs
    · cases rt.sys.threshold.combine (codec.enc (.target v))
        (ACImplementation.sharesOf node.submits v) <;> rfl
    · rfl

theorem alarmIfConflict_fst (codec : Codec.Bytes Message) (node : Node)
    (rt : PInput) (env : Network.Buffer) :
    (ACImplementation.alarmIfConflict codec node rt env).1 =
      alarmNode node := by
  unfold ACImplementation.alarmIfConflict alarmNode
  cases hs : node.confirmed with
  | none => rfl
  | some v =>
    simp only
    split_ifs <;> rfl

theorem submitFirst_snd (codec : Codec.Bytes Message) (node : Node)
    (i : AInput) (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign)
    (hshare : i.sys.threshold.signShare = Network.signShare) :
    (ACImplementation.submitFirst codec node (ninp node i)).2 =
      i.env ∪ subBuf codec node i.ctx := by
  unfold ACImplementation.submitFirst subBuf
  simp only [ninp, Async.Runtime.Input.atNodes]
  cases hs : node.submitted <;> cases hc : i.ctx.submit ()
  case none.some v =>
    simp only [Async.Runtime.Procedures.atNodes_transmit,
      Async.Runtime.Procedures.atNodes_sign,
      Async.Runtime.Procedures.atNodes_threshold,
      Async.Runtime.Threshold.atNodes_signShare, htr, hsign, hshare]
    rw [ABCLemmas.transmitAll_image]
    rfl
  all_goals simp

theorem confirmIfQuorum_snd (codec : Codec.Bytes Message) (node : Node)
    (d : Runtime.Directory.Indexed) (hd : node.params.dir = d)
    (i : AInput) (htr : i.sys.transmit = Network.transmit)
    (E : Network.Buffer) :
    (ACImplementation.confirmIfQuorum codec node (i.atNodes d) E).2 =
      E ∪ confBuf codec node (i.atNodes d) := by
  subst hd
  unfold ACImplementation.confirmIfQuorum confBuf
  cases hs : node.submitted with
  | none => simp
  | some v =>
    simp only
    split_ifs
    · cases (i.atNodes node.params.dir).sys.threshold.combine
        (codec.enc (.target v)) (ACImplementation.sharesOf node.submits v) <;>
      (simp only [Async.Runtime.Input.atNodes,
        Async.Runtime.Procedures.atNodes_transmit, htr,
        ABCLemmas.transmitAll_image, ABCLemmas.transmitter_sendTo,
        Finset.union_assoc, Finset.empty_union]; try rfl)
    · simp

theorem alarmIfConflict_snd (codec : Codec.Bytes Message) (node : Node)
    (d : Runtime.Directory.Indexed) (hd : node.params.dir = d)
    (i : AInput) (htr : i.sys.transmit = Network.transmit)
    (E : Network.Buffer) :
    (ACImplementation.alarmIfConflict codec node (i.atNodes d) E).2 =
      E ∪ alarmBuf codec node := by
  subst hd
  unfold ACImplementation.alarmIfConflict alarmBuf
  cases hs : node.confirmed with
  | none => simp
  | some v =>
    simp only
    split_ifs
    · simp only [Async.Runtime.Input.atNodes,
        Async.Runtime.Procedures.atNodes_transmit, htr,
        ABCLemmas.transmitAll_image]
      rfl
    · simp

theorem handler_fst (codec : Codec.Bytes Message) (n : Node) (i : AInput) :
    (handler codec n i).1 =
      ACImplementation.detectIfConflict (node4 codec n i) := by
  obtain ⟨sys, env, ctx, evt⟩ := i
  cases evt <;>
  simp only [handler, ACImplementation.handle, ninp,
    ACImplementation.handleHelper, Async.Runtime.Input.atNodes, node4, node3,
    node2, node1, msgNode, submitFirst_fst, confirmIfQuorum_fst,
    alarmIfConflict_fst]

section Fields

variable (codec : Codec.Bytes Message) (rt : PInput)

local macro "frame" : tactic =>
  `(tactic| (repeat' (first | split_ifs | split)) <;> rfl)

theorem subNode_params (n : Node) (ctx : ACAPI.Context) :
    (subNode n ctx).params = n.params := by unfold subNode; frame
theorem subNode_submits (n : Node) (ctx : ACAPI.Context) :
    (subNode n ctx).submits = n.submits := by unfold subNode; frame
theorem subNode_confirmed (n : Node) (ctx : ACAPI.Context) :
    (subNode n ctx).confirmed = n.confirmed := by unfold subNode; frame
theorem subNode_light (n : Node) (ctx : ACAPI.Context) :
    (subNode n ctx).light = n.light := by unfold subNode; frame
theorem subNode_lights (n : Node) (ctx : ACAPI.Context) :
    (subNode n ctx).lights = n.lights := by unfold subNode; frame
theorem subNode_alarmed (n : Node) (ctx : ACAPI.Context) :
    (subNode n ctx).alarmed = n.alarmed := by unfold subNode; frame
theorem subNode_fulls (n : Node) (ctx : ACAPI.Context) :
    (subNode n ctx).fulls = n.fulls := by unfold subNode; frame
theorem subNode_detected (n : Node) (ctx : ACAPI.Context) :
    (subNode n ctx).detected = n.detected := by unfold subNode; frame
theorem subNode_notified (n : Node) (ctx : ACAPI.Context) :
    (subNode n ctx).notified = n.notified := by unfold subNode; frame

theorem subNode_submitted (n : Node) (ctx : ACAPI.Context) :
    (subNode n ctx).submitted =
      match n.submitted, ctx.submit () with
      | none, some v => some v
      | s, _ => s := by
  unfold subNode
  cases hs : n.submitted <;> cases hc : ctx.submit () <;> simp [hs]

theorem keepSubmit_params (n : Node) (esigs : List ByteArray) (j : NodeID)
    (v : ByteArray) :
    (ACImplementation.keepSubmit codec n rt esigs j v).params = n.params := by
  unfold ACImplementation.keepSubmit; frame
theorem keepSubmit_submitted (n : Node) (esigs : List ByteArray) (j : NodeID)
    (v : ByteArray) : (ACImplementation.keepSubmit codec n rt esigs j
      v).submitted = n.submitted := by
  unfold ACImplementation.keepSubmit; frame
theorem keepSubmit_confirmed (n : Node) (esigs : List ByteArray) (j : NodeID)
    (v : ByteArray) : (ACImplementation.keepSubmit codec n rt esigs j
      v).confirmed = n.confirmed := by
  unfold ACImplementation.keepSubmit; frame
theorem keepSubmit_light (n : Node) (esigs : List ByteArray) (j : NodeID)
    (v : ByteArray) :
    (ACImplementation.keepSubmit codec n rt esigs j v).light = n.light := by
  unfold ACImplementation.keepSubmit; frame
theorem keepSubmit_lights (n : Node) (esigs : List ByteArray) (j : NodeID)
    (v : ByteArray) :
    (ACImplementation.keepSubmit codec n rt esigs j v).lights = n.lights := by
  unfold ACImplementation.keepSubmit; frame
theorem keepSubmit_alarmed (n : Node) (esigs : List ByteArray) (j : NodeID)
    (v : ByteArray) :
    (ACImplementation.keepSubmit codec n rt esigs j v).alarmed = n.alarmed := by
  unfold ACImplementation.keepSubmit; frame
theorem keepSubmit_fulls (n : Node) (esigs : List ByteArray) (j : NodeID)
    (v : ByteArray) :
    (ACImplementation.keepSubmit codec n rt esigs j v).fulls = n.fulls := by
  unfold ACImplementation.keepSubmit; frame
theorem keepSubmit_detected (n : Node) (esigs : List ByteArray) (j : NodeID)
    (v : ByteArray) : (ACImplementation.keepSubmit codec n rt esigs j
      v).detected = n.detected := by
  unfold ACImplementation.keepSubmit; frame
theorem keepSubmit_notified (n : Node) (esigs : List ByteArray) (j : NodeID)
    (v : ByteArray) : (ACImplementation.keepSubmit codec n rt esigs j
      v).notified = n.notified := by
  unfold ACImplementation.keepSubmit; frame

theorem keepLight_params (n : Node) (v ts : ByteArray) :
    (ACImplementation.keepLight codec n rt v ts).params = n.params := by
  unfold ACImplementation.keepLight; frame
theorem keepLight_submitted (n : Node) (v ts : ByteArray) :
    (ACImplementation.keepLight codec n rt v ts).submitted = n.submitted := by
  unfold ACImplementation.keepLight; frame
theorem keepLight_submits (n : Node) (v ts : ByteArray) :
    (ACImplementation.keepLight codec n rt v ts).submits = n.submits := by
  unfold ACImplementation.keepLight; frame
theorem keepLight_confirmed (n : Node) (v ts : ByteArray) :
    (ACImplementation.keepLight codec n rt v ts).confirmed = n.confirmed := by
  unfold ACImplementation.keepLight; frame
theorem keepLight_light (n : Node) (v ts : ByteArray) :
    (ACImplementation.keepLight codec n rt v ts).light = n.light := by
  unfold ACImplementation.keepLight; frame
theorem keepLight_alarmed (n : Node) (v ts : ByteArray) :
    (ACImplementation.keepLight codec n rt v ts).alarmed = n.alarmed := by
  unfold ACImplementation.keepLight; frame
theorem keepLight_fulls (n : Node) (v ts : ByteArray) :
    (ACImplementation.keepLight codec n rt v ts).fulls = n.fulls := by
  unfold ACImplementation.keepLight; frame
theorem keepLight_detected (n : Node) (v ts : ByteArray) :
    (ACImplementation.keepLight codec n rt v ts).detected = n.detected := by
  unfold ACImplementation.keepLight; frame
theorem keepLight_notified (n : Node) (v ts : ByteArray) :
    (ACImplementation.keepLight codec n rt v ts).notified = n.notified := by
  unfold ACImplementation.keepLight; frame

theorem keepFull_params (n : Node) (v : ByteArray)
    (c : List (NodeID × ByteArray)) :
    (ACImplementation.keepFull codec n rt v c).params = n.params := by
  unfold ACImplementation.keepFull; frame
theorem keepFull_submitted (n : Node) (v : ByteArray)
    (c : List (NodeID × ByteArray)) :
    (ACImplementation.keepFull codec n rt v c).submitted = n.submitted := by
  unfold ACImplementation.keepFull; frame
theorem keepFull_submits (n : Node) (v : ByteArray)
    (c : List (NodeID × ByteArray)) :
    (ACImplementation.keepFull codec n rt v c).submits = n.submits := by
  unfold ACImplementation.keepFull; frame
theorem keepFull_confirmed (n : Node) (v : ByteArray)
    (c : List (NodeID × ByteArray)) :
    (ACImplementation.keepFull codec n rt v c).confirmed = n.confirmed := by
  unfold ACImplementation.keepFull; frame
theorem keepFull_light (n : Node) (v : ByteArray)
    (c : List (NodeID × ByteArray)) :
    (ACImplementation.keepFull codec n rt v c).light = n.light := by
  unfold ACImplementation.keepFull; frame
theorem keepFull_lights (n : Node) (v : ByteArray)
    (c : List (NodeID × ByteArray)) :
    (ACImplementation.keepFull codec n rt v c).lights = n.lights := by
  unfold ACImplementation.keepFull; frame
theorem keepFull_alarmed (n : Node) (v : ByteArray)
    (c : List (NodeID × ByteArray)) :
    (ACImplementation.keepFull codec n rt v c).alarmed = n.alarmed := by
  unfold ACImplementation.keepFull; frame
theorem keepFull_detected (n : Node) (v : ByteArray)
    (c : List (NodeID × ByteArray)) :
    (ACImplementation.keepFull codec n rt v c).detected = n.detected := by
  unfold ACImplementation.keepFull; frame
theorem keepFull_notified (n : Node) (v : ByteArray)
    (c : List (NodeID × ByteArray)) :
    (ACImplementation.keepFull codec n rt v c).notified = n.notified := by
  unfold ACImplementation.keepFull; frame

local macro "msgframe" : tactic =>
  `(tactic| (
    unfold msgNode ACImplementation.handleMessage
    repeat' split
    all_goals simp only [keepSubmit_params, keepSubmit_submitted,
      keepSubmit_confirmed, keepSubmit_light, keepSubmit_alarmed,
      keepSubmit_detected, keepSubmit_notified, keepLight_params,
      keepLight_submitted, keepLight_confirmed, keepLight_light,
      keepLight_alarmed, keepLight_detected, keepLight_notified,
      keepFull_params, keepFull_submitted, keepFull_confirmed, keepFull_light,
      keepFull_alarmed, keepFull_detected, keepFull_notified]
    all_goals simp_all))

theorem msgNode_params (pre n : Node) :
    (msgNode codec pre n rt).params = n.params := by msgframe
theorem msgNode_submitted (pre n : Node) :
    (msgNode codec pre n rt).submitted = n.submitted := by msgframe
theorem msgNode_confirmed (pre n : Node) :
    (msgNode codec pre n rt).confirmed = n.confirmed := by msgframe
theorem msgNode_light (pre n : Node) :
    (msgNode codec pre n rt).light = n.light := by msgframe
theorem msgNode_alarmed (pre n : Node) :
    (msgNode codec pre n rt).alarmed = n.alarmed := by msgframe
theorem msgNode_detected (pre n : Node) :
    (msgNode codec pre n rt).detected = n.detected := by msgframe

theorem msgNode_notified (pre n : Node) : (msgNode codec pre n rt).notified =
      match rt.evt with
      | .message _ _ => pre.confirmed.isSome || n.notified
      | _ => n.notified := by msgframe

end Fields

section Phases

variable (codec : Codec.Bytes Message) (rt : PInput)

theorem keepSubmit_submits (N : Node) (esigs : List ByteArray) (j : NodeID)
    (v : ByteArray) :
    (ACImplementation.keepSubmit codec N rt esigs j v).submits = N.submits ∨
    ∃ sig share, esigs = [sig, share] ∧ N.confirmed = none ∧
      ACImplementation.hasSubmit N.submits j v = false ∧
      ACImplementation.submitValid codec rt.sys.verify
        rt.sys.threshold.verifyShare N.params.size j v [sig, share] = true ∧
      (ACImplementation.keepSubmit codec N rt esigs j v).submits =
        { value := v, signer := j, sig := sig, share := share } ::
          N.submits := by
  unfold ACImplementation.keepSubmit
  split_ifs with hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨hcn, hs⟩, hv⟩ := hc
    split
    · rename_i sig share
      exact Or.inr ⟨sig, share, rfl, hcn, hs, hv, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem keepLight_lights (N : Node) (v ts : ByteArray) :
    (ACImplementation.keepLight codec N rt v ts).lights = N.lights ∨
    (N.alarmed = none ∧ (N.lights.any fun l => l.1 == v) = false ∧
      rt.sys.threshold.verifyThreshold (codec.enc (.target v)) ts () = true ∧
      (ACImplementation.keepLight codec N rt v ts).lights =
        N.lights ++ [(v, ts)]) := by
  unfold ACImplementation.keepLight
  split_ifs with hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at hc
    exact Or.inr ⟨hc.1.1, hc.1.2, hc.2, rfl⟩
  · exact Or.inl rfl

theorem keepFull_fulls (N : Node) (v : ByteArray)
    (c : List (NodeID × ByteArray)) :
    (ACImplementation.keepFull codec N rt v c).fulls = N.fulls ∨
    (N.detected = none ∧ (N.fulls.any fun f => f.1 == v) = false ∧
      ACImplementation.fullValid codec rt.sys.verify N.params.size v c = true ∧
      (ACImplementation.keepFull codec N rt v c).fulls =
        N.fulls ++ [(v, c)]) := by
  unfold ACImplementation.keepFull
  split_ifs with hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at hc
    exact Or.inr ⟨hc.1.1, hc.1.2, hc.2, rfl⟩
  · exact Or.inl rfl

theorem msgNode_submits (pre n : Node) :
    (msgNode codec pre n rt).submits = n.submits ∨
    ∃ j v sig share, n.confirmed = none ∧
      ACImplementation.hasSubmit n.submits j v = false ∧
      ACImplementation.submitValid codec rt.sys.verify
        rt.sys.threshold.verifyShare n.params.size j v [sig, share] = true ∧
      (msgNode codec pre n rt).submits =
        { value := v, signer := j, sig := sig, share := share } ::
          n.submits := by
  unfold msgNode ACImplementation.handleMessage
  split
  · rename_i emsg esigs _
    generalize hN : (if pre.confirmed.isSome = true then
      { n with notified := true } else n) = N
    have hNs : N.submits = n.submits ∧ N.confirmed = n.confirmed ∧
        N.params = n.params := by
      subst hN; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    split
    · rename_i j v _
      rcases keepSubmit_submits codec rt N esigs j v with h | ⟨sig, share, -,
          hc, hs, hv, h⟩
      · left; rw [h, hNs.1]
      · right
        rw [hNs.1, hNs.2.1, hNs.2.2] at *
        exact ⟨j, v, sig, share, hc, hs, hv, h⟩
    all_goals first
      | (left; rw [keepLight_submits, hNs.1])
      | (left; rw [keepFull_submits, hNs.1])
      | (left; exact hNs.1)
  · exact Or.inl rfl

theorem msgNode_lights (pre n : Node) :
    (msgNode codec pre n rt).lights = n.lights ∨
    ∃ v ts, n.alarmed = none ∧ (n.lights.any fun l => l.1 == v) = false ∧
      rt.sys.threshold.verifyThreshold (codec.enc (.target v)) ts () = true ∧
      (msgNode codec pre n rt).lights = n.lights ++ [(v, ts)] := by
  unfold msgNode ACImplementation.handleMessage
  split
  · rename_i emsg esigs _
    generalize hN : (if pre.confirmed.isSome = true then
      { n with notified := true } else n) = N
    have hNs : N.lights = n.lights ∧ N.alarmed = n.alarmed := by
      subst hN; split_ifs <;> exact ⟨rfl, rfl⟩
    split
    · left; rw [keepSubmit_lights, hNs.1]
    · rename_i v ts _
      rcases keepLight_lights codec rt N v ts with h | ⟨ha, hl, hv, h⟩
      · left; rw [h, hNs.1]
      · right
        rw [hNs.1, hNs.2] at *
        exact ⟨v, ts, ha, hl, hv, h⟩
    · left; rw [keepFull_lights, hNs.1]
    all_goals (left; exact hNs.1)
  · exact Or.inl rfl

theorem msgNode_fulls (pre n : Node) :
    (msgNode codec pre n rt).fulls = n.fulls ∨
    ∃ v c, n.detected = none ∧ (n.fulls.any fun f => f.1 == v) = false ∧
      ACImplementation.fullValid codec rt.sys.verify n.params.size v c = true ∧
      (msgNode codec pre n rt).fulls = n.fulls ++ [(v, c)] := by
  unfold msgNode ACImplementation.handleMessage
  split
  · rename_i emsg esigs _
    generalize hN : (if pre.confirmed.isSome = true then
      { n with notified := true } else n) = N
    have hNs : N.fulls = n.fulls ∧ N.detected = n.detected ∧
        N.params = n.params := by
      subst hN; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    split
    · left; rw [keepSubmit_fulls, hNs.1]
    · left; rw [keepLight_fulls, hNs.1]
    · rename_i v c _
      rcases keepFull_fulls codec rt N v c with h | ⟨ha, hl, hv, h⟩
      · left; rw [h, hNs.1]
      · right
        rw [hNs.1, hNs.2.1, hNs.2.2] at *
        exact ⟨v, c, ha, hl, hv, h⟩
    all_goals (left; exact hNs.1)
  · exact Or.inl rfl

theorem confNode_params (n : Node) : (confNode codec n rt).params = n.params :=
  by unfold confNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem confNode_submitted (n : Node) :
    (confNode codec n rt).submitted = n.submitted :=
  by unfold confNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem confNode_submits (n : Node) :
    (confNode codec n rt).submits = n.submits :=
  by unfold confNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem confNode_lights (n : Node) : (confNode codec n rt).lights = n.lights :=
  by unfold confNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem confNode_alarmed (n : Node) :
    (confNode codec n rt).alarmed = n.alarmed :=
  by unfold confNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem confNode_fulls (n : Node) : (confNode codec n rt).fulls = n.fulls :=
  by unfold confNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem confNode_detected (n : Node) :
    (confNode codec n rt).detected = n.detected :=
  by unfold confNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem confNode_notified (n : Node) :
    (confNode codec n rt).notified = n.notified :=
  by unfold confNode; (repeat' (first | split_ifs | split)) <;> rfl

theorem confNode_cases (n : Node) :
    (∃ v, ConfCond n v ∧ (confNode codec n rt).confirmed = some v ∧
      (confNode codec n rt).light =
        (if (rt.sys.threshold.combine (codec.enc (.target v))
          (ACImplementation.sharesOf n.submits v)).isSome then some v
        else n.light)) ∨
    ((¬ ∃ v, ConfCond n v) ∧ (confNode codec n rt).confirmed = n.confirmed ∧
      (confNode codec n rt).light = n.light) := by
  unfold confNode
  cases hs : n.submitted with
  | none =>
    right
    refine ⟨fun ⟨v, h, _⟩ => ?_, rfl, rfl⟩
    rw [hs] at h; cases h
  | some v =>
    simp only
    split_ifs with hc
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none,
        decide_eq_true_eq] at hc
      left
      refine ⟨v, ⟨hs, hc⟩, ?_⟩
      cases rt.sys.threshold.combine (codec.enc (.target v))
        (ACImplementation.sharesOf n.submits v) <;> exact ⟨rfl, rfl⟩
    · right
      refine ⟨fun ⟨w, ⟨hw, h1, h2⟩⟩ => ?_, rfl, rfl⟩
      rw [hs] at hw
      obtain rfl := Option.some.inj hw
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none,
        decide_eq_true_eq, not_and] at hc
      exact hc h1 h2

theorem alarmNode_params (n : Node) : (alarmNode n).params = n.params :=
  by unfold alarmNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem alarmNode_submitted (n : Node) :
    (alarmNode n).submitted = n.submitted :=
  by unfold alarmNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem alarmNode_submits (n : Node) : (alarmNode n).submits = n.submits :=
  by unfold alarmNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem alarmNode_confirmed (n : Node) :
    (alarmNode n).confirmed = n.confirmed :=
  by unfold alarmNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem alarmNode_light (n : Node) : (alarmNode n).light = n.light :=
  by unfold alarmNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem alarmNode_lights (n : Node) : (alarmNode n).lights = n.lights :=
  by unfold alarmNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem alarmNode_fulls (n : Node) : (alarmNode n).fulls = n.fulls :=
  by unfold alarmNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem alarmNode_detected (n : Node) : (alarmNode n).detected = n.detected :=
  by unfold alarmNode; (repeat' (first | split_ifs | split)) <;> rfl
theorem alarmNode_notified (n : Node) : (alarmNode n).notified = n.notified :=
  by unfold alarmNode; (repeat' (first | split_ifs | split)) <;> rfl

theorem alarmNode_cases (n : Node) :
    (∃ v, n.confirmed = some v ∧ n.alarmed = none ∧
      (n.lights.any fun l => l.1 != v) = true ∧
      (alarmNode n).alarmed = some v) ∨
    ((¬ ∃ v, n.confirmed = some v ∧ n.alarmed = none ∧
      (n.lights.any fun l => l.1 != v) = true) ∧
      (alarmNode n).alarmed = n.alarmed) := by
  unfold alarmNode
  cases hc : n.confirmed with
  | none =>
    right
    refine ⟨fun ⟨v, h, _⟩ => (by cases h), rfl⟩
  | some v =>
    simp only
    split_ifs with h
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      exact Or.inl ⟨v, rfl, h.1, h.2, rfl⟩
    · right
      refine ⟨fun ⟨w, hw, h1, h2⟩ => ?_, rfl⟩
      obtain rfl := Option.some.inj hw
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, not_and] at h
      exact absurd h2 (by simpa using h h1)

theorem detect_params (n : Node) :
    (ACImplementation.detectIfConflict n).params = n.params :=
  by unfold ACImplementation.detectIfConflict
     (repeat' (first | split_ifs | split)) <;> rfl
theorem detect_submitted (n : Node) :
    (ACImplementation.detectIfConflict n).submitted = n.submitted :=
  by unfold ACImplementation.detectIfConflict
     (repeat' (first | split_ifs | split)) <;> rfl
theorem detect_submits (n : Node) :
    (ACImplementation.detectIfConflict n).submits = n.submits :=
  by unfold ACImplementation.detectIfConflict
     (repeat' (first | split_ifs | split)) <;> rfl
theorem detect_confirmed (n : Node) :
    (ACImplementation.detectIfConflict n).confirmed = n.confirmed :=
  by unfold ACImplementation.detectIfConflict
     (repeat' (first | split_ifs | split)) <;> rfl
theorem detect_light (n : Node) :
    (ACImplementation.detectIfConflict n).light = n.light :=
  by unfold ACImplementation.detectIfConflict
     (repeat' (first | split_ifs | split)) <;> rfl
theorem detect_lights (n : Node) :
    (ACImplementation.detectIfConflict n).lights = n.lights :=
  by unfold ACImplementation.detectIfConflict
     (repeat' (first | split_ifs | split)) <;> rfl
theorem detect_alarmed (n : Node) :
    (ACImplementation.detectIfConflict n).alarmed = n.alarmed :=
  by unfold ACImplementation.detectIfConflict
     (repeat' (first | split_ifs | split)) <;> rfl
theorem detect_fulls (n : Node) :
    (ACImplementation.detectIfConflict n).fulls = n.fulls :=
  by unfold ACImplementation.detectIfConflict
     (repeat' (first | split_ifs | split)) <;> rfl
theorem detect_notified (n : Node) :
    (ACImplementation.detectIfConflict n).notified = n.notified :=
  by unfold ACImplementation.detectIfConflict
     (repeat' (first | split_ifs | split)) <;> rfl

theorem detect_cases (n : Node) :
    (∃ v1 c1 v2 c2 r, n.detected = none ∧ n.fulls = (v1, c1) :: (v2, c2) :: r ∧
      (ACImplementation.detectIfConflict n).detected =
        some (ACImplementation.culprits v1 c1 v2 c2)) ∨
    ((n.detected = none → n.fulls.length ≤ 1) ∧
      (ACImplementation.detectIfConflict n).detected = n.detected) := by
  unfold ACImplementation.detectIfConflict
  cases hd : n.detected with
  | some F =>
    right
    refine ⟨fun h => (by cases h), ?_⟩
    exact hd
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    split
    · rename_i v1 c1 v2 c2 r hf
      exact Or.inl ⟨v1, c1, v2, c2, r, trivial, hf, rfl⟩
    · rename_i hf
      right
      refine ⟨fun _ => ?_, hd⟩
      match h : n.fulls with
      | [] => simp
      | [_] => simp
      | (a1, b1) :: (a2, b2) :: r => exact absurd h (hf a1 b1 a2 b2 r)

end Phases

section StepFields

variable (codec : Codec.Bytes Message) (n : Node) (i : AInput)

theorem node2_params : (node2 codec n i).params = n.params := by
  simp [node2, node1, msgNode_params, subNode_params]
theorem node2_submitted :
    (node2 codec n i).submitted = (subNode n i.ctx).submitted := by
  simp [node2, node1, msgNode_submitted]
theorem node2_confirmed : (node2 codec n i).confirmed = n.confirmed := by
  simp [node2, node1, msgNode_confirmed, subNode_confirmed]
theorem node2_light : (node2 codec n i).light = n.light := by
  simp [node2, node1, msgNode_light, subNode_light]
theorem node2_alarmed : (node2 codec n i).alarmed = n.alarmed := by
  simp [node2, node1, msgNode_alarmed, subNode_alarmed]
theorem node2_detected : (node2 codec n i).detected = n.detected := by
  simp [node2, node1, msgNode_detected, subNode_detected]

theorem step_params : (handler codec n i).1.params = n.params := by
  simp [handler_fst, node4, node3, detect_params, alarmNode_params,
    confNode_params, node2_params]
theorem step_submitted :
    (handler codec n i).1.submitted = (subNode n i.ctx).submitted := by
  simp [handler_fst, node4, node3, detect_submitted, alarmNode_submitted,
    confNode_submitted, node2_submitted]
theorem step_submits :
    (handler codec n i).1.submits = (node2 codec n i).submits := by
  simp [handler_fst, node4, node3, detect_submits, alarmNode_submits,
    confNode_submits]
theorem step_lights :
    (handler codec n i).1.lights = (node2 codec n i).lights := by
  simp [handler_fst, node4, node3, detect_lights, alarmNode_lights,
    confNode_lights]
theorem step_fulls : (handler codec n i).1.fulls = (node2 codec n i).fulls := by
  simp [handler_fst, node4, node3, detect_fulls, alarmNode_fulls,
    confNode_fulls]
theorem step_notified :
    (handler codec n i).1.notified = (node2 codec n i).notified := by
  simp [handler_fst, node4, node3, detect_notified, alarmNode_notified,
    confNode_notified]
theorem step_confirmed :
    (handler codec n i).1.confirmed = (node3 codec n i).confirmed := by
  simp [handler_fst, node4, detect_confirmed, alarmNode_confirmed]
theorem step_light : (handler codec n i).1.light = (node3 codec n i).light := by
  simp [handler_fst, node4, detect_light, alarmNode_light]
theorem step_alarmed :
    (handler codec n i).1.alarmed = (node4 codec n i).alarmed := by
  simp [handler_fst, detect_alarmed]
theorem step_detected : (handler codec n i).1.detected =
    (ACImplementation.detectIfConflict (node4 codec n i)).detected := by
  simp [handler_fst]

theorem node4_detected : (node4 codec n i).detected = n.detected := by
  simp [node4, node3, alarmNode_detected, confNode_detected, node2_detected]
theorem node4_fulls : (node4 codec n i).fulls = (node2 codec n i).fulls := by
  simp [node4, node3, alarmNode_fulls, confNode_fulls]
theorem node3_alarmed : (node3 codec n i).alarmed = n.alarmed := by
  simp [node3, confNode_alarmed, node2_alarmed]
theorem node3_lights : (node3 codec n i).lights = (node2 codec n i).lights := by
  simp [node3, confNode_lights]
theorem node3_submits :
    (node3 codec n i).submits = (node2 codec n i).submits := by
  simp [node3, confNode_submits]
theorem node3_submitted :
    (node3 codec n i).submitted = (subNode n i.ctx).submitted := by
  simp [node3, confNode_submitted, node2_submitted]
theorem node3_params : (node3 codec n i).params = n.params := by
  simp [node3, confNode_params, node2_params]

end StepFields

theorem handler_snd (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign)
    (hshare : i.sys.threshold.signShare = Network.signShare) :
    (handler codec n i).2 = i.env ∪ (subBuf codec n i.ctx ∪
      confBuf codec (node2 codec n i) (ninp n i) ∪
      alarmBuf codec (node3 codec n i)) := by
  have h1 := submitFirst_snd codec n i htr hsign hshare
  have h3 := fun E => confirmIfQuorum_snd codec (node2 codec n i) n.params.dir
    (by rw [node2_params]) i htr E
  have h4 := fun E => alarmIfConflict_snd codec (node3 codec n i) n.params.dir
    (by rw [node3_params]) i htr E
  obtain ⟨sys, env, ctx, evt⟩ := i
  simp only at htr h1 h3 h4
  cases evt <;>
  · simp only [handler, ACImplementation.handle, ACImplementation.handleHelper]
    simp only [ninp, Async.Runtime.Input.atNodes] at h1 h3 h4 ⊢
    simp only [node3, node2, node1, msgNode, ninp, Async.Runtime.Input.atNodes,
      submitFirst_fst, confirmIfQuorum_fst] at h3 h4 ⊢
    rw [h1, h3, h4]
    simp only [Finset.union_assoc]

end Async.ACRemoveNetwork
