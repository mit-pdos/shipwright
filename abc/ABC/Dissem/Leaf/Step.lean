import ABC.Lemmas
import ABC.Dissem.Implementation

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)

namespace Async.DissemRemoveNetwork

abbrev Node := DissemImplementation.Node

abbrev Message := DissemImplementation.Message

abbrev AInput :=
  Async.Runtime.Input Network.Buffer DissemAPI.Context LazySignature

def handler (codec : Codec.Bytes Message) :
    Async.Runtime.Handler Node Network.Buffer DissemAPI.Context LazySignature :=
  DissemImplementation.handle codec

abbrev nsys (n : Node) (i : AInput) :
    Async.NodeRuntime.Procedures Network.Buffer LazySignature :=
  i.sys.atNodes n.params.dir

def propTx (codec : Codec.Bytes Message) (dir : Runtime.Directory.Indexed)
    (v : ByteArray) (d : NodeID) : Network.Transmission :=
  { dest := dir.address! d, msg := codec.enc (.propose v),
    sigs := [.sig (codec.enc (.propose v))] }

def wakeTx (codec : Codec.Bytes Message) (dir : Runtime.Directory.Indexed)
    (i : NodeID) : Network.Transmission :=
  { dest := dir.address! i, msg := codec.enc .wake, sigs := [] }

def proposeNow (n : Node) (ctx : DissemAPI.Context) : Option ByteArray :=
  match n.proposed, ctx.propose () with
  | none, some v => if n.params.id = n.params.leader then some v else none
  | _, _ => none

def propNode (n : Node) (ctx : DissemAPI.Context) : Node :=
  match proposeNow n ctx with
  | some v => { n with proposed := some v }
  | none => n

def propBuf (codec : Codec.Bytes Message) (n : Node) (ctx : DissemAPI.Context) :
    Network.Buffer :=
  match proposeNow n ctx with
  | some v => (Finset.range n.params.size).image (propTx codec n.params.dir v)
  | none => ∅

def recordNow (codec : Codec.Bytes Message)
    (verify : Async.NodeRuntime.Verifier) (n : Node)
    (emsg : Network.Message) (esigs : List ByteArray) : Option ByteArray :=
  match codec.dec emsg with
  | some (.propose v) =>
    if n.recorded.isNone && DissemImplementation.proposalValid codec verify
        n.params.size n.params.leader v esigs then some v else none
  | _ => none

def msgNode (codec : Codec.Bytes Message) (verify : Async.NodeRuntime.Verifier)
    (n : Node) (emsg : Network.Message) (esigs : List ByteArray) : Node :=
  let n1 := if n.recorded.isSome then { n with notified := true } else n
  match recordNow codec verify n emsg esigs with
  | some v => { n1 with recorded := some v }
  | none => n1

def msgBuf (codec : Codec.Bytes Message) (verify : Async.NodeRuntime.Verifier)
    (n : Node) (emsg : Network.Message) (esigs : List ByteArray) :
    Network.Buffer :=
  match recordNow codec verify n emsg esigs with
  | some _ => ABCLemmas.sendTo n.params.dir n.params.id (codec.enc .wake) []
  | none => ∅

def stepNode (codec : Codec.Bytes Message) (n : Node) (i : AInput) : Node :=
  match i.evt with
  | .interrupt => propNode n i.ctx
  | .message emsg esigs => msgNode codec (nsys n i).verify
      (propNode n i.ctx) emsg esigs

def stepBuf (codec : Codec.Bytes Message) (n : Node) (i : AInput) :
    Network.Buffer :=
  propBuf codec n i.ctx ∪
    match i.evt with
    | .interrupt => ∅
    | .message emsg esigs =>
      msgBuf codec (nsys n i).verify (propNode n i.ctx) emsg esigs

theorem propNode_params (n : Node) (ctx : DissemAPI.Context) :
    (propNode n ctx).params = n.params := by
  unfold propNode; split <;> rfl

theorem proposeFirst_eq (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign) :
    DissemImplementation.proposeFirst codec n (i.atNodes n.params.dir) =
      (propNode n i.ctx, i.env ∪ propBuf codec n i.ctx) := by
  unfold DissemImplementation.proposeFirst propNode propBuf proposeNow
  simp only [Async.Runtime.Input.atNodes]
  cases hp : n.proposed <;> cases hc : i.ctx.propose ()
  case none.some v =>
    simp only
    split_ifs
    · simp only [Async.Runtime.Procedures.atNodes_transmit,
        Async.Runtime.Procedures.atNodes_sign, htr, hsign]
      rw [ABCLemmas.transmitAll_image]
      rfl
    · simp
  all_goals simp

theorem handleMessage_eq (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (htr : i.sys.transmit = Network.transmit) (E : Network.Buffer)
    (emsg : Network.Message) (esigs : List ByteArray) :
    DissemImplementation.handleMessage codec n (i.atNodes n.params.dir) E
        emsg esigs = (msgNode codec (nsys n i).verify n emsg esigs,
        E ∪ msgBuf codec (nsys n i).verify n emsg esigs) := by
  unfold DissemImplementation.handleMessage msgNode msgBuf recordNow
  simp only [Async.Runtime.Input.atNodes, nsys,
    Async.Runtime.Procedures.atNodes_verify] at *
  rcases hd : codec.dec emsg with _ | (v | _)
  · simp
  · by_cases hr : n.recorded.isSome = true
    · have hr' : n.recorded.isNone = false := by
        cases h : n.recorded <;> simp_all
      simp [hr, hr']
    · have hr' : n.recorded.isNone = true := by
        cases h : n.recorded <;> simp_all
      by_cases hv : DissemImplementation.proposalValid codec
          (n.params.dir.verifier i.sys.verify)
          n.params.size n.params.leader v esigs = true
      · simp only [hr, hr', hv, Bool.and_self, ↓reduceIte, Bool.false_eq_true,
          Async.Runtime.Procedures.atNodes_transmit, htr,
          ABCLemmas.transmitter_sendTo]
      · simp [hr, hv]
  · simp

theorem handler_eq (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign) :
    handler codec n i = (stepNode codec n i, i.env ∪ stepBuf codec n i) := by
  have h1 := proposeFirst_eq codec n i htr hsign
  obtain ⟨sys, env, ctx, evt⟩ := i
  simp only at htr hsign h1
  cases evt with
  | interrupt =>
    simp only [handler, DissemImplementation.handle,
      DissemImplementation.handleHelper] at h1 ⊢
    simp only [Async.Runtime.Input.atNodes] at h1 ⊢
    rw [h1]
    simp [stepNode, stepBuf]
  | message emsg esigs =>
    simp only [handler, DissemImplementation.handle,
      DissemImplementation.handleHelper] at h1 ⊢
    simp only [Async.Runtime.Input.atNodes] at h1 ⊢
    rw [h1]
    have h2 := handleMessage_eq codec (propNode n ctx)
      { sys := sys, env := env, ctx := ctx, evt := .message emsg esigs } htr
      (env ∪ propBuf codec n ctx) emsg esigs
    simp only [Async.Runtime.Input.atNodes, propNode_params] at h2
    rw [h2]
    simp [stepNode, stepBuf, Finset.union_assoc, propNode_params]

theorem propNode_recorded (n : Node) (ctx : DissemAPI.Context) :
    (propNode n ctx).recorded = n.recorded := by
  unfold propNode; split <;> rfl

theorem propNode_notified (n : Node) (ctx : DissemAPI.Context) :
    (propNode n ctx).notified = n.notified := by
  unfold propNode; split <;> rfl

theorem propNode_proposed (n : Node) (ctx : DissemAPI.Context) :
    (propNode n ctx).proposed =
      match proposeNow n ctx with
      | some v => some v
      | none => n.proposed := by
  unfold propNode; split <;> rfl

theorem proposeNow_some (n : Node) (ctx : DissemAPI.Context) (v : ByteArray)
    (h : proposeNow n ctx = some v) :
    n.proposed = none ∧ ctx.propose () = some v ∧
      n.params.id = n.params.leader := by
  unfold proposeNow at h
  cases hp : n.proposed <;> cases hc : ctx.propose () <;>
    simp only [hp, hc, reduceCtorEq] at h
  split_ifs at h with hl
  · cases h; exact ⟨rfl, rfl, hl⟩

theorem proposeNow_of (n : Node) (ctx : DissemAPI.Context) (v : ByteArray)
    (hp : n.proposed = none) (hc : ctx.propose () = some v)
    (hl : n.params.id = n.params.leader) : proposeNow n ctx = some v := by
  simp [proposeNow, hp, hc, hl]

theorem propNode_proposed_some (n : Node) (ctx : DissemAPI.Context)
    (w : ByteArray) (h : n.proposed = some w) :
    (propNode n ctx).proposed = some w := by
  have : proposeNow n ctx = none := by unfold proposeNow; rw [h]
  rw [propNode_proposed, this, h]

theorem propNode_proposed_cases (n : Node) (ctx : DissemAPI.Context)
    (v : ByteArray) (h : (propNode n ctx).proposed = some v) :
    n.proposed = some v ∨ proposeNow n ctx = some v := by
  rw [propNode_proposed] at h
  split at h
  · cases h; right; assumption
  · left; exact h

theorem msgNode_params (codec : Codec.Bytes Message)
    (verify : Async.NodeRuntime.Verifier) (n : Node) (emsg : Network.Message)
    (esigs : List ByteArray) :
    (msgNode codec verify n emsg esigs).params = n.params := by
  dsimp only [msgNode]; split_ifs <;> split <;> rfl

theorem msgNode_proposed (codec : Codec.Bytes Message)
    (verify : Async.NodeRuntime.Verifier) (n : Node) (emsg : Network.Message)
    (esigs : List ByteArray) :
    (msgNode codec verify n emsg esigs).proposed = n.proposed := by
  dsimp only [msgNode]; split_ifs <;> split <;> rfl

theorem msgNode_recorded (codec : Codec.Bytes Message)
    (verify : Async.NodeRuntime.Verifier) (n : Node) (emsg : Network.Message)
    (esigs : List ByteArray) : (msgNode codec verify n emsg esigs).recorded =
      match recordNow codec verify n emsg esigs with
      | some v => some v
      | none => n.recorded := by
  dsimp only [msgNode]; split_ifs <;> split <;> rfl

theorem msgNode_notified (codec : Codec.Bytes Message)
    (verify : Async.NodeRuntime.Verifier) (n : Node) (emsg : Network.Message)
    (esigs : List ByteArray) : (msgNode codec verify n emsg esigs).notified =
      (n.notified || n.recorded.isSome) := by
  dsimp only [msgNode]
  split_ifs with h <;> split <;> simp_all

theorem recordNow_some (codec : Codec.Bytes Message)
    (verify : Async.NodeRuntime.Verifier) (n : Node) (emsg : Network.Message)
    (esigs : List ByteArray) (v : ByteArray)
    (h : recordNow codec verify n emsg esigs = some v) :
    n.recorded = none ∧ codec.dec emsg = some (.propose v) ∧
      DissemImplementation.proposalValid codec verify n.params.size
        n.params.leader v esigs = true := by
  unfold recordNow at h
  split at h
  · rename_i w hd
    split_ifs at h with hc
    · cases h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      exact ⟨hc.1, hd, hc.2⟩
  all_goals cases h

theorem recordNow_of (codec : Codec.Bytes Message)
    (verify : Async.NodeRuntime.Verifier) (n : Node) (emsg : Network.Message)
    (esigs : List ByteArray) (v : ByteArray) (hr : n.recorded = none)
    (hd : codec.dec emsg = some (.propose v))
    (hv : DissemImplementation.proposalValid codec verify n.params.size
        n.params.leader v esigs = true) :
    recordNow codec verify n emsg esigs = some v := by
  simp [recordNow, hd, hr, hv]

theorem mem_stepBuf (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (tx : Network.Transmission) (htx : tx ∈ stepBuf codec n i) :
    (∃ v d, proposeNow n i.ctx = some v ∧ d < n.params.size ∧
      tx = propTx codec n.params.dir v d) ∨
    (∃ emsg esigs v, i.evt = .message emsg esigs ∧
      recordNow codec (nsys n i).verify (propNode n i.ctx) emsg esigs =
        some v ∧ n.params.id < n.params.size ∧
      tx = wakeTx codec n.params.dir n.params.id) := by
  unfold stepBuf at htx
  simp only [Finset.mem_union] at htx
  rcases htx with h | h
  · left
    unfold propBuf at h
    split at h
    · rename_i v hv
      simp only [Finset.mem_image, Finset.mem_range] at h
      obtain ⟨d, hd, rfl⟩ := h
      exact ⟨v, d, hv, hd, rfl⟩
    · simp at h
  · right
    split at h
    · simp at h
    · rename_i emsg esigs hevt
      unfold msgBuf at h
      split at h
      · rename_i v hv
        rw [ABCLemmas.mem_sendTo, propNode_params] at h
        exact ⟨emsg, esigs, v, hevt, hv, h.1, h.2⟩
      · simp at h

theorem propTx_mem (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (v : ByteArray) (hv : proposeNow n i.ctx = some v) (d : NodeID)
    (hd : d < n.params.size) :
    propTx codec n.params.dir v d ∈ stepBuf codec n i := by
  unfold stepBuf propBuf
  simp only [hv, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact Or.inl ⟨d, hd, rfl⟩

theorem wakeTx_mem (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (emsg : Network.Message) (esigs : List ByteArray) (v : ByteArray)
    (hevt : i.evt = .message emsg esigs)
    (hv : recordNow codec (nsys n i).verify (propNode n i.ctx) emsg esigs =
      some v) (hlt : n.params.id < n.params.size) :
    wakeTx codec n.params.dir n.params.id ∈ stepBuf codec n i := by
  unfold stepBuf msgBuf
  rw [hevt]
  simp only [hv, propNode_params, Finset.mem_union]
  exact Or.inr (ABCLemmas.mem_sendTo.2 ⟨hlt, rfl⟩)

end Async.DissemRemoveNetwork
