import ABC.AC.Leaf.InvarNext
import ABC.AC.Properties

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.ACRemoveNetwork

def absNode (n : Node) : AbstractAC.Node :=
  { submitted := n.submitted, confirmed := n.confirmed, light := n.light,
    alarmed := n.alarmed, detected := n.detected, notified := n.notified }

def interpretExtra (codec : Codec.Bytes Message)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node) :
    AbstractAC.ExtraState :=
  {}

def interpretNode (codec : Codec.Bytes Message)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (id : NodeID) (n : Node) : AbstractAC.Node :=
  absNode n

def label (n' : Node) : AbstractAC.ExtraTransition :=
  { confirm := n'.confirmed.isSome, light := n'.light.isSome,
    alarm := n'.alarmed.isSome, detect := n'.detected, notify := n'.notified }

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (tr : Network.Transition ACAPI.Context Nonce) :
    AbstractAC.ExtraTransition :=
  match tr with
  | .local_ dest ctx l =>
    match st.nodes[dest]? with
    | some (some n) => label (handler codec n (ABCLemmas.inp crypto st ctx
        (Network.transitionEvent crypto (.local_ dest ctx l)))).1
    | _ => .noop
  | .global _ => .noop

abbrev interp (codec : Codec.Bytes Message)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node) :
    AbstractAC.State :=
  ProofBuilder.interpretStateExtra codec params interpretExtra interpretNode st

theorem interp_nodes (codec : Codec.Bytes Message)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node) :
    (interp codec params st).nodes = st.nodes.map (Option.map absNode) := by
  apply List.ext_getElem
  · simp [ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes,
      Dafny.Seq.getElem_gen, List.getElem_map]
    split <;> simp_all [interpretNode]

theorem anode_ext {x y : AbstractAC.Node} (h1 : x.submitted = y.submitted)
    (h2 : x.confirmed = y.confirmed) (h3 : x.light = y.light)
    (h4 : x.alarmed = y.alarmed) (h5 : x.detected = y.detected)
    (h6 : x.notified = y.notified) : x = y := by
  cases x; cases y; simp_all

theorem detOk_detectable (nodes : List (Option Node))
    (F : List (NodeID × ByteArray)) (h : DetOk (Network.honestNodes nodes) F) :
    AbstractAC.Detectable (nodes.map (Option.map absNode))
    (F.map Prod.fst) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun j hj => ?_, ?_⟩
  · have := hon_false.1 (h2 j hj)
    have hlt : j < nodes.length := by
      rcases Nat.lt_or_ge j nodes.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at this; cases this
    simp only [AbstractAC.dishonest, Finset.mem_filter, Finset.mem_range,
      List.length_map, List.getElem?_map, this, Option.map_some,
      Option.map_none]
    exact ⟨hlt, trivial⟩
  · simpa [Network.honestNodes] using h3

theorem confirmable_of_count {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st) (l : List ACImplementation.Submit)
    (hl : ∀ s ∈ l, SubmitOk crypto codec params.length
      (Network.honestNodes st.nodes) st.sched.signed st.sched.shared s)
    (hnd : (l.map fun s => (s.signer, s.value)).Nodup) (v : ByteArray)
    (hq : ABCCommon.quorum params.length ≤ ACImplementation.count l v) :
    AbstractAC.Confirmable (st.nodes.map (Option.map absNode)) v := by
  unfold AbstractAC.Confirmable
  have hsub := count_le_card l v hnd
    (AbstractAC.submitters (st.nodes.map (Option.map absNode)) v ∪
      AbstractAC.dishonest (st.nodes.map (Option.map absNode))) (by
    intro s hs hv
    obtain ⟨hlt, hver, -⟩ := hl s hs
    rw [← hI.length] at hlt
    rw [hv] at hver
    simp only [Finset.mem_union, AbstractAC.submitters, AbstractAC.dishonest,
      Finset.mem_filter, Finset.mem_range, List.length_map, List.getElem?_map]
    rcases hon_cases hlt with ⟨nj, hj⟩ | hnone
    · left
      obtain ⟨w, hw, he⟩ := hI.signed _ _ _ (verify_honest crypto _ hj hver) hj
      have := ABCLemmas.enc_injective hinv he
      simp only [ACMessage.Message.submit.injEq, true_and] at this
      subst this
      refine ⟨hlt, absNode nj, ?_, hw⟩
      rw [honestNode_map]; exact ⟨nj, hj, rfl⟩
    · right
      exact ⟨hlt, by rw [hnone]; rfl⟩)
  rw [List.length_map, hI.length]
  calc ABCCommon.quorum params.length ≤ ACImplementation.count l v := hq
    _ ≤ _ := hsub
    _ ≤ _ := Finset.card_union_le _ _

theorem combine_isSome {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option ACAPI.Parameters))
    (st : Network.State Node) (hI : Invar crypto addr codec params st)
    (l : List ACImplementation.Submit)
    (hl : ∀ s ∈ l, SubmitOk crypto codec params.length
      (Network.honestNodes st.nodes) st.sched.signed st.sched.shared s)
    (hnd : (l.map fun s => (s.signer, s.value)).Nodup) (v : ByteArray)
    (hq : ABCCommon.quorum params.length ≤ ACImplementation.count l v)
    (ht : crypto.threshold ≤ ABCCommon.quorum params.length) :
    (Network.combine crypto (Network.honestNodes st.nodes) st.sched.shared
      (codec.enc (.target v)) (ACImplementation.sharesOf l v)).isSome =
        true := by
  unfold Network.combine
  dsimp only
  split_ifs with hc
  · rfl
  exfalso
  apply hc
  refine le_trans ht (le_trans hq ?_)
  rw [count_eq_card l v hnd]
  apply Finset.card_le_card
  intro j hj
  simp only [List.mem_toFinset, List.mem_map, mem_submitsOf] at hj
  obtain ⟨s, ⟨hs, hv⟩, rfl⟩ := hj
  have hmem := sharesOf_mem l v s hs hv
  rw [Finset.mem_filter, Dafny.Map.mem_keys]
  refine ⟨hmem, ?_, ?_⟩
  · have := (hl s hs).1
    simpa [Network.honestNodes, hI.length] using this
  · rw [Dafny.Map.mem_iff_get?_isSome, Option.isSome_iff_exists] at hmem
    obtain ⟨sh, hsh⟩ := hmem
    obtain ⟨s', hs', hv', hj', hsh'⟩ := sharesOf_get? l v _ sh hsh
    refine ⟨sh, hsh, ?_⟩
    have := (hl s' hs').2.2
    rw [hv', hj', hsh'] at this
    exact this

section SpecFields

open AbstractAC

local macro "aframe" : tactic =>
  `(tactic| ((repeat' (first | split_ifs | split)) <;> rfl))

variable (t : Nat) (nodes : Nodes) (s : Step) (a : AbstractAC.Node)

theorem submitStep_frame (o : Option ByteArray) :
    (submitStep o a).confirmed = a.confirmed ∧
      (submitStep o a).light = a.light ∧ (submitStep o a).alarmed = a.alarmed ∧
    (submitStep o a).detected = a.detected ∧
    (submitStep o a).notified = a.notified := by
  unfold submitStep; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem confirmStep_frame (lbl : ExtraTransition) :
    (confirmStep t nodes lbl a).alarmed = a.alarmed ∧
    (confirmStep t nodes lbl a).detected = a.detected ∧
    (confirmStep t nodes lbl a).notified = a.notified := by
  unfold confirmStep
  split
  · split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
theorem alarmStep_frame (lbl : ExtraTransition) :
    (alarmStep lbl a).light = a.light ∧
      (alarmStep lbl a).detected = a.detected ∧
    (alarmStep lbl a).notified = a.notified ∧
    (alarmStep lbl a).confirmed = a.confirmed := by
  unfold alarmStep; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem detectStep_frame (lbl : ExtraTransition) :
    (detectStep nodes lbl a).light = a.light ∧
    (detectStep nodes lbl a).alarmed = a.alarmed ∧
    (detectStep nodes lbl a).notified = a.notified ∧
    (detectStep nodes lbl a).confirmed = a.confirmed := by
  unfold detectStep
  split
  · split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
theorem notifyStep_frame (m : Bool) (lbl : ExtraTransition)
    (pre : AbstractAC.Node) : (notifyStep m lbl pre a).light = a.light ∧
    (notifyStep m lbl pre a).alarmed = a.alarmed ∧
    (notifyStep m lbl pre a).detected = a.detected ∧
    (notifyStep m lbl pre a).confirmed = a.confirmed ∧
    (notifyStep m lbl pre a).submitted = a.submitted := by
  unfold notifyStep; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem localStep_submitted : (localStep t nodes s a).submitted =
    (submitStep s.offer a).submitted := by
  simp only [localStep, (notifyStep_frame _ _ _ _).2.2.2.2,
    detectStep_submitted, alarmStep_submitted, confirmStep_submitted]
theorem localStep_confirmed : (localStep t nodes s a).confirmed =
    (confirmStep t nodes s.label (submitStep s.offer a)).confirmed := by
  simp only [localStep, (notifyStep_frame _ _ _ _).2.2.2.1,
    (detectStep_frame _ _ _).2.2.2, (alarmStep_frame _ _).2.2.2]
theorem localStep_light : (localStep t nodes s a).light =
    (confirmStep t nodes s.label (submitStep s.offer a)).light := by
  simp only [localStep, (notifyStep_frame _ _ _ _).1,
    (detectStep_frame _ _ _).1, (alarmStep_frame _ _).1]
theorem localStep_alarmed : (localStep t nodes s a).alarmed = (alarmStep s.label
      (confirmStep t nodes s.label (submitStep s.offer a))).alarmed := by
  simp only [localStep, (notifyStep_frame _ _ _ _).2.1,
    (detectStep_frame _ _ _).2.1]
theorem localStep_detected : (localStep t nodes s a).detected =
    (detectStep nodes s.label (alarmStep s.label
      (confirmStep t nodes s.label (submitStep s.offer a)))).detected := by
  simp only [localStep, (notifyStep_frame _ _ _ _).2.2.1]
theorem localStep_notified : (localStep t nodes s a).notified =
    if s.label.notify = true ∧ s.message = true ∧ a.confirmed.isSome = true
    then true else a.notified := by
  simp only [localStep, notifyStep]
  split_ifs
  · rfl
  · simp only [(detectStep_frame _ _ _).2.2.1, (alarmStep_frame _ _).2.2.1,
      (confirmStep_frame _ _ _ _).2.2, (submitStep_frame _ _).2.2.2.2]

end SpecFields

def msgOf {Nonce : Type} : Network.LocalTransition Nonce → Bool
  | .interrupt => false
  | .message .. => true

theorem step_abstract {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st) (dest : NodeID)
    (ctx : ACAPI.Context) (l : Network.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes dest n) :
    AbstractAC.localStep crypto.threshold (st.nodes.map (Option.map absNode))
      { dest := dest, offer := ctx.submit (), message := msgOf l,
        label := label (after crypto codec st dest ctx l n) } (absNode n) =
      absNode (after crypto codec st dest ctx l n) := by
  have hN := hI.nodes dest n hn
  have hsize : n.params.size = params.length := (hI.params_eq dest n hn).2.1
  have hok := step_nodeOk crypto hinv params st hI dest n hn ctx
    (Network.transitionEvent crypto (.local_ dest ctx l))
  simp only [after]
  set i := inpAt crypto st ctx (Network.transitionEvent crypto
    (.local_ dest ctx l)) with hi
  have hctx : i.ctx = ctx := rfl
  have hcomb : (ninp n i).sys.threshold.combine =
      Network.combine crypto (Network.honestNodes st.nodes) st.sched.shared :=
    inp_combine hI hn ctx _
  have e2c := node2_confirmed codec n i
  have e2l := node2_light codec n i
  have e2a := node2_alarmed codec n i
  have e2d := node2_detected codec n i
  have e2p := node2_params codec n i
  have e2s := node2_submitted codec n i
  have hconf := confNode_cases codec (ninp n i) (node2 codec n i)
  have hal := alarmNode_cases (node3 codec n i)
  have hdet := detect_cases (node4 codec n i)
  have e3a := node3_alarmed codec n i
  have e4d := node4_detected codec n i
  rw [show confNode codec (node2 codec n i) (ninp n i) = node3 codec n i
    from rfl] at hconf
  rw [show alarmNode (node3 codec n i) = node4 codec n i from rfl] at hal
  rw [hcomb] at hconf
  have f_sub := step_submitted codec n i
  have f_subs := step_submits codec n i
  have f_not := step_notified codec n i
  have f_conf := step_confirmed codec n i
  have f_light := step_light codec n i
  have f_al := step_alarmed codec n i
  have f_det := step_detected codec n i
  rw [hctx] at f_sub e2s
  have hnot2 := msgNode_notified codec (ninp n i) n (node1 n i)
  rw [show msgNode codec n (node1 n i) (ninp n i) = node2 codec n i
    from rfl, node1, subNode_notified] at hnot2
  have hev : (ninp n i).evt =
      Network.transitionEvent crypto (.local_ dest ctx l) := rfl
  rw [hev] at hnot2
  generalize (handler codec n i).1 = n' at *
  set a1 := AbstractAC.submitStep (ctx.submit ()) (absNode n) with ha1
  have ha1s : a1.submitted = n'.submitted := by
    rw [f_sub, subNode_submitted, ha1]
    cases hs : n.submitted <;> cases ctx.submit () <;>
      simp [AbstractAC.submitStep, absNode, hs]
  obtain ⟨ha1c, ha1l, ha1a, ha1d, -⟩ :=
      submitStep_frame (absNode n) (ctx.submit ())
  rw [← ha1] at ha1c ha1l ha1a ha1d
  simp only [absNode] at ha1c ha1l ha1a ha1d
  have hc2 : (AbstractAC.confirmStep crypto.threshold
      (st.nodes.map (Option.map absNode)) (label n') a1).confirmed =
        n'.confirmed ∧
      (AbstractAC.confirmStep crypto.threshold
      (st.nodes.map (Option.map absNode)) (label n') a1).light = n'.light := by
    unfold AbstractAC.confirmStep
    rw [f_conf, f_light]
    rcases hconf with ⟨v, ⟨h1, h2, h3⟩, hw, hl⟩ | ⟨hnot, h, hl⟩
    · rw [ha1s, f_sub, ← e2s, h1]
      simp only
      have hcf :
          AbstractAC.Confirmable (st.nodes.map (Option.map absNode)) v := by
        refine confirmable_of_count crypto hinv params st hI
          (node2 codec n i).submits ?_ ?_ v ?_
        · intro s hs; rw [← f_subs] at hs; exact hok.submits_ok s hs
        · rw [← f_subs]; exact hok.submits_nodup
        · rw [e2p, hsize] at h3; exact h3
      have hn0 : n.confirmed = none := by rw [← e2c]; exact h2
      rw [ite_eq_left ⟨by simp [label, f_conf, hw], by rw [ha1c, hn0], hcf⟩]
      refine ⟨hw.symm, ?_⟩
      have hl0 : n.light = none := by
        cases h0 : n.light with
        | none => rfl
        | some w => rw [hN.light_confirmed w h0] at hn0; cases hn0
      simp only
      by_cases hs1 : (Network.combine crypto (Network.honestNodes st.nodes)
          st.sched.shared (codec.enc (.target v))
          (ACImplementation.sharesOf (node2 codec n i).submits v)).isSome = true
      · rw [ite_eq_left hs1] at hl
        rw [hl, ite_eq_left (Or.inr (by simp [label, f_light, hl]))]
      · rw [ite_eq_right hs1, e2l, hl0] at hl
        rw [hl, ite_eq_right, ha1l, hl0]
        rintro (ht | hll)
        · refine hs1 (combine_isSome crypto codec params st hI _ ?_ ?_ v ?_ ?_)
          · intro s hs; rw [← f_subs] at hs; exact hok.submits_ok s hs
          · rw [← f_subs]; exact hok.submits_nodup
          · rw [e2p, hsize] at h3; exact h3
          · simpa [hI.length] using ht
        · simp [label, f_light, hl] at hll
    · rw [h, e2c, hl, e2l]
      split
      · rw [ite_eq_right]
        · exact ⟨ha1c, ha1l⟩
        rintro ⟨hlc, hcn, -⟩
        rw [ha1c] at hcn
        simp only [label, f_conf, h, e2c, hcn, Option.isSome_none,
          Bool.false_eq_true] at hlc
      · exact ⟨ha1c, ha1l⟩
  apply anode_ext
  · rw [localStep_submitted]
    exact ha1s
  · rw [localStep_confirmed]; exact hc2.1
  · rw [localStep_light]; exact hc2.2
  ·
    rw [localStep_alarmed]
    generalize hA : AbstractAC.confirmStep crypto.threshold
      (st.nodes.map (Option.map absNode)) (label n') a1 = a2 at hc2
    have ha2a : a2.alarmed = n.alarmed := by
      rw [← hA, (confirmStep_frame _ _ _ _).1, ha1a]
    simp only [absNode]
    unfold AbstractAC.alarmStep
    rw [f_al]
    rcases hal with ⟨v, h1, h2, -, hw⟩ | ⟨-, h⟩
    · rw [ite_eq_left ⟨by simp [label, f_al, hw], by rw [ha2a, ← e3a, h2],
        by rw [hc2.1, f_conf, h1]; rfl⟩]
      simp only [hc2.1, f_conf, h1, hw]
    · rw [h, e3a]
      split_ifs with hg
      · exfalso
        obtain ⟨hla, hna, -⟩ := hg
        rw [ha2a] at hna
        simp only [label, f_al, h, e3a, hna, Option.isSome_none,
          Bool.false_eq_true] at hla
      · exact ha2a
  ·
    rw [localStep_detected]
    generalize hA : AbstractAC.alarmStep (label n') (AbstractAC.confirmStep
      crypto.threshold (st.nodes.map (Option.map absNode)) (label n') a1) = a3
    have ha3d : a3.detected = n.detected := by
      rw [← hA, (alarmStep_frame _ _).2.1,
          (confirmStep_frame _ _ _ _).2.1, ha1d]
    simp only [absNode]
    unfold AbstractAC.detectStep
    have hld : (label n').detect = n'.detected := rfl
    rw [hld, f_det]
    rcases hdet with ⟨v1, c1, v2, c2, r, h1, -, hw⟩ | ⟨-, h⟩
    · rw [hw]
      simp only
      have hdt := detOk_detectable st.nodes _ (hok.detected_ok _
        (by rw [f_det, hw]))
      rw [ite_eq_left ⟨by rw [ha3d, ← e4d, h1], hdt⟩]
    · rw [h, e4d]
      cases hd : n.detected with
      | none => exact ha3d.trans hd
      | some F =>
        simp only
        rw [ite_eq_right]
        · rw [ha3d, hd]
        · rintro ⟨h0, -⟩
          rw [ha3d, hd] at h0; cases h0
  ·
    rw [localStep_notified]
    simp only [absNode]
    rw [f_not, hnot2]
    have hlab : (label n').notify = n'.notified := rfl
    rcases l with _ | ⟨src, msg, presigs⟩
    · simp [msgOf, Network.transitionEvent]
    · simp only [msgOf, Network.transitionEvent]
      rw [hlab, f_not, hnot2]
      simp only [Network.transitionEvent]
      cases n.confirmed.isSome <;> cases n.notified <;> simp

end Async.ACRemoveNetwork
