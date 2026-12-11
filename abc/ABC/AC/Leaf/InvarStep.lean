import ABC.AC.Leaf.NodeOk

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.ACRemoveNetwork

structure StepFacts (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (n' : Node) : Prop where
  params : n'.params = n.params
  submitted : ∀ w, n.submitted = some w → n'.submitted = some w
  submitted_new : ∀ v, n.submitted = none → n'.submitted = some v →
    i.ctx.submit () = some v
  submitted_offer : ∀ v, n.submitted = none → i.ctx.submit () = some v →
    n'.submitted = some v
  confirmed : ∀ w, n.confirmed = some w → n'.confirmed = some w
  confirmed_new : ∀ v, n.confirmed = none → n'.confirmed = some v →
    ConfCond (node2 codec n i) v
  light : ∀ w, n.light = some w → n'.light = some w
  light_new : ∀ v, n.light = none → n'.light = some v →
    ConfCond (node2 codec n i) v ∧ ∃ ts,
      (ninp n i).sys.threshold.combine (codec.enc (.target v))
        (ACImplementation.sharesOf (node2 codec n i).submits v) = some ts
  alarmed : ∀ w, n.alarmed = some w → n'.alarmed = some w
  alarmed_new : ∀ v, n.alarmed = none → n'.alarmed = some v →
    (node3 codec n i).confirmed = some v ∧ (node3 codec n i).alarmed = none ∧
    ((node3 codec n i).lights.any fun l => l.1 != v) = true
  detected : ∀ F, n.detected = some F → n'.detected = some F
  notified : n.notified = true → n'.notified = true
  notified_msg : ∀ m sg, i.evt = .message m sg → n.confirmed.isSome = true →
    n'.notified = true
  submits : ∀ s ∈ n.submits, s ∈ n'.submits
  submits_frozen : n.confirmed.isSome = true → n'.submits = n.submits
  submits3 : n'.submits = (node3 codec n i).submits
  lights : ∀ l ∈ n.lights, l ∈ n'.lights
  fulls : ∀ f ∈ n.fulls, f ∈ n'.fulls

theorem step_facts (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (hlc : ∀ w, n.light = some w → n.confirmed = some w) :
    StepFacts codec n i (handler codec n i).1 := by
  have e2c := node2_confirmed codec n i
  have e2l := node2_light codec n i
  have e2a := node2_alarmed codec n i
  have e2d := node2_detected codec n i
  have hconf := confNode_cases codec (ninp n i) (node2 codec n i)
  have hal := alarmNode_cases (node3 codec n i)
  have hdet := detect_cases (node4 codec n i)
  have e3a := node3_alarmed codec n i
  have e4d := node4_detected codec n i
  rw [show confNode codec (node2 codec n i) (ninp n i) = node3 codec n i
    from rfl] at hconf
  rw [show alarmNode (node3 codec n i) = node4 codec n i from rfl] at hal
  have hsub := msgNode_submits codec (ninp n i) n (node1 n i)
  have hlig := msgNode_lights codec (ninp n i) n (node1 n i)
  have hful := msgNode_fulls codec (ninp n i) n (node1 n i)
  rw [show msgNode codec n (node1 n i) (ninp n i) = node2 codec n i
    from rfl] at hsub hlig hful
  simp only [node1, subNode_submits, subNode_confirmed, subNode_lights,
    subNode_fulls] at hsub hlig hful
  have f_sub := step_submitted codec n i
  have f_subs := step_submits codec n i
  have f_lig := step_lights codec n i
  have f_ful := step_fulls codec n i
  have f_not := step_notified codec n i
  have f_conf := step_confirmed codec n i
  have f_light := step_light codec n i
  have f_al := step_alarmed codec n i
  have f_det := step_detected codec n i
  have f_par := step_params codec n i
  have e3s := node3_submits codec n i
  generalize (handler codec n i).1 = n' at *
  have c3 : ∀ w, n.confirmed = some w →
      (node3 codec n i).confirmed = some w := by
    intro w hw
    rcases hconf with ⟨v, ⟨-, h2, -⟩, -⟩ | ⟨-, h, -⟩
    · rw [e2c, hw] at h2; cases h2
    · rw [h, e2c, hw]
  refine ⟨f_par, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro w hw; rw [f_sub]; exact subNode_some n i.ctx w hw
  · intro v hn hv
    rw [f_sub] at hv
    rcases subNode_cases n i.ctx v hv with h | ⟨-, h⟩
    · rw [hn] at h; cases h
    · exact h
  · intro v hn hv
    rw [f_sub, subNode_submitted, hn, hv]
  · intro w hw; rw [f_conf]; exact c3 w hw
  · intro v hn hv
    rw [f_conf] at hv
    rcases hconf with ⟨w, hc, hw, -⟩ | ⟨-, h, -⟩
    · rw [hw] at hv; obtain rfl := Option.some.inj hv; exact hc
    · rw [h, e2c, hn] at hv; cases hv
  · intro w hw
    rw [f_light]
    rcases hconf with ⟨v, ⟨-, h2, -⟩, -, -⟩ | ⟨-, -, h⟩
    · rw [e2c, hlc w hw] at h2; cases h2
    · rw [h, e2l, hw]
  · intro v hn hv
    rw [f_light] at hv
    rcases hconf with ⟨w, hc, -, hl⟩ | ⟨-, -, h⟩
    · rw [hl] at hv
      split_ifs at hv with hs
      · obtain rfl := Option.some.inj hv
        exact ⟨hc, Option.isSome_iff_exists.1 hs⟩
      · rw [e2l, hn] at hv; cases hv
    · rw [h, e2l, hn] at hv; cases hv
  · intro w hw
    rw [f_al]
    rcases hal with ⟨v, -, h2, -, -⟩ | ⟨-, h⟩
    · rw [e3a, hw] at h2; cases h2
    · rw [h, e3a, hw]
  · intro v hn hv
    rw [f_al] at hv
    rcases hal with ⟨w, h1, h2, h3, hw⟩ | ⟨-, h⟩
    · rw [hw] at hv; obtain rfl := Option.some.inj hv; exact ⟨h1, h2, h3⟩
    · rw [h, e3a, hn] at hv; cases hv
  · intro F hF
    rw [f_det]
    rcases hdet with ⟨-, -, -, -, -, h1, -, -⟩ | ⟨-, h⟩
    · rw [e4d, hF] at h1; cases h1
    · rw [h, e4d, hF]
  · intro h
    rw [f_not, node2, msgNode_notified]
    split
    · rw [node1, subNode_notified, h]; simp
    · rw [node1, subNode_notified, h]
  · intro m sg he hc
    rw [f_not, node2, msgNode_notified]
    simp only [ninp, Async.Runtime.Input.atNodes, he, hc, Bool.true_or]
  · intro s hs
    rw [f_subs]
    rcases hsub with h | ⟨_, _, _, _, -, -, -, h⟩
    · rw [h]; exact hs
    · rw [h]; exact List.mem_cons_of_mem _ hs
  · intro hc
    rw [f_subs]
    rcases hsub with h | ⟨-, -, -, -, h', -, -, -⟩
    · exact h
    · rw [h'] at hc; cases hc
  · rw [f_subs, e3s]
  · intro l hl
    rw [f_lig]
    rcases hlig with h | ⟨_, _, -, -, -, h⟩
    · rw [h]; exact hl
    · rw [h]; exact List.mem_append_left _ hl
  · intro f hf
    rw [f_ful]
    rcases hful with h | ⟨_, _, -, -, -, h⟩
    · rw [h]; exact hf
    · rw [h]; exact List.mem_append_left _ hf

noncomputable abbrev after {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : Network.State Node) (dest : NodeID)
    (ctx : ACAPI.Context) (l : Network.LocalTransition Nonce) (n : Node) :
    Node :=
  (handler codec n (inpAt crypto st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l)))).1

section Deliveries

variable {Nonce : Type} (crypto : Cryptosystem Nonce)
  {addr : Network.Addresses crypto.members}
  {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
  {params : List (Option ACAPI.Parameters)}
  (st : Network.State Node) (hI : Invar crypto addr codec params st)
  (dest : NodeID) (ctx : ACAPI.Context)
  (l : Network.LocalTransition Nonce) (n : Node)
  (hn : HonestNode st.nodes dest n)

include hinv hI hn in
theorem delivers_submit (j : NodeID) (v : ByteArray)
    (hdl : ABCLemmas.Delivers (.local_ dest ctx l) (submitEvent codec j v dest))
    (hc : n.confirmed = none)
    (hs : ACImplementation.hasSubmit n.submits j v = false)
    (hj : j < n.params.size)
    (hsg : Envelope.mk j (codec.enc (.submit j v)) ∈ st.sched.signed)
    (hsh : Envelope.mk j (codec.enc (.target v)) ∈ st.sched.shared) :
    ACImplementation.hasSubmit (after crypto codec st dest ctx l n).submits j
      v = true := by
  rcases l with _ | ⟨src, msg, presigs⟩
  · exact hdl.elim
  obtain ⟨_, rfl, rfl, hps⟩ := hdl
  obtain ⟨n1, n2, rfl⟩ := ABCLemmas.presigs_pair presigs _ _ hps
  simp only [after, ABCLemmas.event_pair]
  exact deliver_submit crypto hinv st hI ctx n hn _ v n1 n2 hc hs hj hsg hsh

include hinv hI hn in
theorem delivers_light (j : NodeID) (v : ByteArray)
    (hdl : ABCLemmas.Delivers (.local_ dest ctx l)
      (lightEvent crypto codec j v dest))
    (ha : n.alarmed = none) (hl : ∀ l ∈ n.lights, l.1 ≠ v)
    (hv : Network.verifyThreshold crypto (Network.honestNodes st.nodes)
      st.sched.shared (codec.enc (.target v))
      (crypto.combined (codec.enc (.target v))) () = true) :
    (v, crypto.combined (codec.enc (.target v))) ∈
      (after crypto codec st dest ctx l n).lights := by
  rcases l with _ | ⟨src, msg, presigs⟩
  · exact hdl.elim
  obtain ⟨_, rfl, rfl, hps⟩ := hdl
  obtain rfl := ABCLemmas.presigs_none presigs hps
  simp only [after, ABCLemmas.event_none]
  exact deliver_light crypto hinv st hI ctx n hn v _ ha hl hv

include hinv hI hn in
theorem delivers_full (j : NodeID) (v : ByteArray)
    (c : List (NodeID × ByteArray))
    (hdl : ABCLemmas.Delivers (.local_ dest ctx l) (fullEvent codec j v c dest))
    (hd : n.detected = none) (hf : ∀ f ∈ n.fulls, f.1 ≠ v)
    (hv : ACImplementation.fullValid codec
      (Network.verify crypto (Network.honestNodes st.nodes) st.sched.signed)
      n.params.size v c = true) :
    (v, c) ∈ (after crypto codec st dest ctx l n).fulls := by
  rcases l with _ | ⟨src, msg, presigs⟩
  · exact hdl.elim
  obtain ⟨_, rfl, rfl, hps⟩ := hdl
  obtain rfl := ABCLemmas.presigs_none presigs hps
  simp only [after, ABCLemmas.event_none]
  exact deliver_full crypto hinv st hI ctx n hn v c hd hf hv

theorem delivers_notify (e : Network.MessageEvent)
    (hdl : ABCLemmas.Delivers (.local_ dest ctx l) e)
    (hlc : ∀ w, n.light = some w → n.confirmed = some w)
    (hc : n.confirmed.isSome = true) :
    (after crypto codec st dest ctx l n).notified = true := by
  rcases l with _ | ⟨src, msg, presigs⟩
  · exact hdl.elim
  exact (step_facts codec n _ hlc).notified_msg _ _ rfl hc

end Deliveries

end Async.ACRemoveNetwork
