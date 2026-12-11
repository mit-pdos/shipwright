import ABC.AC.Leaf.NodeStep

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.ACRemoveNetwork

theorem fullValid_iff (codec : Codec.Bytes Message)
    (vf : Async.NodeRuntime.Verifier) (size : Nat) (v : ByteArray)
    (c : List (NodeID × ByteArray)) :
    ACImplementation.fullValid codec vf size v c = true ↔
      ABCCommon.quorum size ≤ c.length ∧ (c.map Prod.fst).Nodup ∧
      ∀ p ∈ c, p.1 < size ∧ vf p.1 (codec.enc (.submit p.1 v)) p.2 () =
        true := by
  unfold ACImplementation.fullValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  tauto

theorem cert_valid {Nonce : Type} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes Message} {size : Nat} {hon : List Bool}
    {signed shared : Finset Envelope} {n : Node}
    (h : NodeOk crypto codec size hon signed shared n) {v : ByteArray}
    (hc : n.confirmed = some v) :
    ACImplementation.fullValid codec (Network.verify crypto hon signed) size v
      (ACImplementation.certOf n.submits v) = true := by
  rw [fullValid_iff]
  refine ⟨?_, ?_, ?_⟩
  · have := h.count_ge v hc
    simpa [ACImplementation.certOf, ACImplementation.count] using this
  · have := signers_nodup n.submits v h.submits_nodup
    simpa [ACImplementation.certOf, List.map_map, Function.comp_def] using this
  · intro p hp
    simp only [ACImplementation.certOf, List.mem_map, mem_submitsOf] at hp
    obtain ⟨s, ⟨hs, rfl⟩, rfl⟩ := hp
    obtain ⟨h1, h2, -⟩ := h.submits_ok s hs
    exact ⟨h1, h2⟩

theorem honest_one_value {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    {params : List (Option ACAPI.Parameters)} {st : Network.State Node}
    (hI : Invar crypto addr codec params st) {j : NodeID} {nj : Node}
    (hj : HonestNode st.nodes j nj) {v1 v2 s1 s2 : ByteArray}
    (h1 : Network.verify crypto (Network.honestNodes st.nodes) st.sched.signed
      j (codec.enc (.submit j v1)) s1 () = true)
    (h2 : Network.verify crypto (Network.honestNodes st.nodes) st.sched.signed
      j (codec.enc (.submit j v2)) s2 () = true) : v1 = v2 := by
  obtain ⟨w1, hw1, he1⟩ := hI.signed _ _ _ (verify_honest crypto _ hj h1) hj
  obtain ⟨w2, hw2, he2⟩ := hI.signed _ _ _ (verify_honest crypto _ hj h2) hj
  have e1 := ABCLemmas.enc_injective hinv he1
  have e2 := ABCLemmas.enc_injective hinv he2
  simp only [ACMessage.Message.submit.injEq, true_and] at e1 e2
  rw [hw1] at hw2
  rw [e1, e2, Option.some.inj hw2]

theorem culprits_detOk {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    {params : List (Option ACAPI.Parameters)} {st : Network.State Node}
    (hI : Invar crypto addr codec params st) (v1 v2 : ByteArray)
    (c1 c2 : List (NodeID × ByteArray)) (hne : v1 ≠ v2)
    (h1 : ACImplementation.fullValid codec (Network.verify crypto
      (Network.honestNodes st.nodes) st.sched.signed) params.length v1 c1 =
        true) (h2 : ACImplementation.fullValid codec (Network.verify crypto
      (Network.honestNodes st.nodes) st.sched.signed) params.length v2 c2 =
        true) : DetOk (Network.honestNodes st.nodes)
      (ACImplementation.culprits v1 c1 v2 c2) := by
  rw [fullValid_iff] at h1 h2
  obtain ⟨hq1, hn1, hp1⟩ := h1
  obtain ⟨hq2, hn2, hp2⟩ := h2
  have hlen : (Network.honestNodes st.nodes).length = params.length := by
    simp [Network.honestNodes, hI.length]
  refine ⟨culprits_nodup v1 c1 v2 c2 hn1, ?_, ?_⟩
  · intro j hj
    rw [List.mem_map] at hj
    obtain ⟨jp, hjp, rfl⟩ := hj
    obtain ⟨p, hp, q, hq, hpj, hqj, -⟩ := mem_culprits v1 c1 v2 c2 jp hjp
    obtain ⟨hlt, hv1⟩ := hp1 p hp
    obtain ⟨-, hv2⟩ := hp2 q hq
    rw [hpj] at hlt hv1
    rw [hqj] at hv2
    rcases hon_cases (nodes := st.nodes) (j := jp.1)
      (by rw [hI.length]; exact hlt)
      with ⟨nj, hj⟩ | hnone
    · exact absurd (honest_one_value crypto hinv hI hj hv1 hv2) hne
    · exact hon_false.2 hnone
  · rw [hlen]
    have := culprits_length v1 c1 v2 c2 params.length hn1 hn2
      (fun p hp => (hp1 p hp).1) (fun p hp => (hp2 p hp).1)
    omega

theorem culprits_check (codec : Codec.Bytes Message)
    (vf : Async.NodeRuntime.Verifier) (size : Nat) (v1 v2 : ByteArray)
    (c1 c2 : List (NodeID × ByteArray)) (hne : v1 ≠ v2)
    (h1 : ACImplementation.fullValid codec vf size v1 c1 = true)
    (h2 : ACImplementation.fullValid codec vf size v2 c2 = true) :
    ∀ jp ∈ ACImplementation.culprits v1 c1 v2 c2,
      ACImplementation.checkCulprit codec vf size jp.1 jp.2 = true := by
  rw [fullValid_iff] at h1 h2
  intro jp hjp
  obtain ⟨p, hp, q, hq, hpj, hqj, he⟩ := mem_culprits v1 c1 v2 c2 jp hjp
  obtain ⟨hlt, hv1⟩ := h1.2.2 p hp
  obtain ⟨-, hv2⟩ := h2.2.2 q hq
  rw [hpj] at hlt hv1
  rw [hqj] at hv2
  unfold ACImplementation.checkCulprit
  rw [he, ACAPI.decodeProof_encodeProof]
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨hlt, hne⟩, hv1⟩, hv2⟩

theorem step_msg {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) {params : List (Option ACAPI.Parameters)}
    (st : Network.State Node) (hI : Invar crypto addr codec params st)
    {dest : NodeID} (ctx : ACAPI.Context) (evt : Event) (n : Node)
    (hn : HonestNode st.nodes dest n) :
    let i := inpAt crypto st ctx evt
    let hon := Network.honestNodes st.nodes
    ((node2 codec n i).submits = n.submits ∨
      ∃ j v sig share, n.confirmed = none ∧
        ACImplementation.hasSubmit n.submits j v = false ∧
        ACImplementation.submitValid codec
          (Network.verify crypto hon st.sched.signed)
          (Network.verifyShare crypto hon st.sched.shared) n.params.size j v
          [sig, share] = true ∧
        (node2 codec n i).submits =
          { value := v, signer := j, sig := sig, share := share } ::
            n.submits) ∧
    ((node2 codec n i).lights = n.lights ∨
      ∃ v ts, n.alarmed = none ∧ (n.lights.any fun l => l.1 == v) = false ∧
        Network.verifyThreshold crypto hon st.sched.shared
          (codec.enc (.target v)) ts () = true ∧
        (node2 codec n i).lights = n.lights ++ [(v, ts)]) ∧
    ((node2 codec n i).fulls = n.fulls ∨
      ∃ v c, n.detected = none ∧ (n.fulls.any fun f => f.1 == v) = false ∧
        ACImplementation.fullValid codec
          (Network.verify crypto hon st.sched.signed) n.params.size v c = true ∧
        (node2 codec n i).fulls = n.fulls ++ [(v, c)]) := by
  intro i hon
  have h1 := msgNode_submits codec (ninp n (inpAt crypto st ctx evt)) n
    (node1 n (inpAt crypto st ctx evt))
  have h2 := msgNode_lights codec (ninp n (inpAt crypto st ctx evt)) n
    (node1 n (inpAt crypto st ctx evt))
  have h3 := msgNode_fulls codec (ninp n (inpAt crypto st ctx evt)) n
    (node1 n (inpAt crypto st ctx evt))
  simp only [node1, subNode_submits, subNode_confirmed, subNode_params,
    subNode_lights, subNode_alarmed, subNode_fulls,
      subNode_detected] at h1 h2 h3
  simp only [inp_submitValid hI hn ctx evt] at h1
  simp only [inp_verifyThreshold] at h2
  simp only [inp_fullValid hI hn ctx evt] at h3
  exact ⟨h1, h2, h3⟩

theorem step_nodeOk {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st) (dest : NodeID) (n : Node)
    (hn : HonestNode st.nodes dest n) (ctx : ACAPI.Context) (evt : Event) :
    NodeOk crypto codec params.length (Network.honestNodes st.nodes)
      st.sched.signed st.sched.shared
      (handler codec n (inpAt crypto st ctx evt)).1 := by
  have hN := hI.nodes dest n hn
  have hsize : n.params.size = params.length := (hI.params_eq dest n hn).2.1
  obtain ⟨hsub, hlig, hful⟩ := step_msg crypto codec st hI ctx evt n hn
  rw [hsize] at hsub hful
  set i := inpAt crypto st ctx evt with hi
  have hctx : i.ctx = ctx := rfl
  have hcomb : (ninp n i).sys.threshold.combine =
      Network.combine crypto (Network.honestNodes st.nodes) st.sched.shared :=
    inp_combine hI hn ctx evt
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
  have e3l := node3_lights codec n i
  have e3s := node3_submits codec n i
  have e3sub := node3_submitted codec n i
  have e4d := node4_detected codec n i
  have e4f := node4_fulls codec n i
  rw [show confNode codec (node2 codec n i) (ninp n i) = node3 codec n i
    from rfl] at hconf
  rw [show alarmNode (node3 codec n i) = node4 codec n i from rfl] at hal
  rw [hcomb] at hconf
  have f_sub := step_submitted codec n i
  have f_subs := step_submits codec n i
  have f_lig := step_lights codec n i
  have f_ful := step_fulls codec n i
  have f_not := step_notified codec n i
  have f_conf := step_confirmed codec n i
  have f_light := step_light codec n i
  have f_al := step_alarmed codec n i
  have f_det := step_detected codec n i
  rw [hctx] at f_sub e2s e3sub
  generalize (handler codec n i).1 = n' at *
  have c3 : ∀ w, n.confirmed = some w →
      (node3 codec n i).confirmed = some w := by
    intro w hw
    rcases hconf with ⟨v, ⟨-, h2, -⟩, -⟩ | ⟨-, h, -⟩
    · rw [e2c, hw] at h2; cases h2
    · rw [h, e2c, hw]
  have hfo : ∀ f ∈ n'.fulls, ACImplementation.fullValid codec
      (Network.verify crypto (Network.honestNodes st.nodes) st.sched.signed)
      params.length f.1 f.2 = true := by
    intro f hf
    rw [f_ful] at hf
    rcases hful with h | ⟨v, c, -, -, hv, h⟩
    · rw [h] at hf; exact hN.fulls_ok f hf
    · rw [h, List.mem_append, List.mem_singleton] at hf
      rcases hf with hf | rfl
      · exact hN.fulls_ok f hf
      · exact hv
  have hfn : (n'.fulls.map Prod.fst).Nodup := by
    rw [f_ful]
    rcases hful with h | ⟨v, c, -, hany, -, h⟩
    · rw [h]; exact hN.fulls_nodup
    · rw [h, List.map_append, List.nodup_append]
      refine ⟨hN.fulls_nodup, List.nodup_singleton _, ?_⟩
      intro a ha b hb hab
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb hab
      simp only [List.any_eq_false, beq_iff_eq] at hany
      rw [List.mem_map] at ha
      obtain ⟨f, hf, rfl⟩ := ha
      exact hany f hf rfl
  have hpair : ∀ v1 c1 v2 c2 r, (node4 codec n i).fulls =
      (v1, c1) :: (v2, c2) :: r →
      v1 ≠ v2 ∧ ACImplementation.fullValid codec (Network.verify crypto
        (Network.honestNodes st.nodes) st.sched.signed) params.length v1 c1 =
          true ∧
      ACImplementation.fullValid codec (Network.verify crypto
        (Network.honestNodes st.nodes) st.sched.signed) params.length v2 c2 =
          true := by
    intro v1 c1 v2 c2 r hf
    rw [e4f, ← f_ful] at hf
    refine ⟨?_, hfo _ (by rw [hf]; exact List.mem_cons_self),
      hfo _ (by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)⟩
    have := hfn
    rw [hf] at this
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at this
    exact this.1.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro v hv
    rw [f_conf] at hv
    rw [f_sub]
    rcases hconf with ⟨w, ⟨h1, -, -⟩, hw, -⟩ | ⟨-, h, -⟩
    · rw [hw] at hv; rw [← e2s, h1, hv]
    · rw [h, e2c] at hv
      exact subNode_some n ctx v (hN.confirmed_submitted v hv)
  ·
    intro v hv
    rw [f_light] at hv
    rw [f_conf]
    rcases hconf with ⟨w, ⟨-, h2, -⟩, hw, hl⟩ | ⟨-, h, hl⟩
    · rw [hl] at hv
      split_ifs at hv
      · rw [hw, hv]
      · rw [e2l] at hv
        rw [e2c] at h2
        rw [hN.light_confirmed v hv] at h2; cases h2
    · rw [hl, e2l] at hv
      exact c3 v (hN.light_confirmed v hv)
  ·
    intro v hv
    rw [f_al] at hv
    rw [f_conf]
    rcases hal with ⟨w, h1, -, -, hw⟩ | ⟨-, h⟩
    · rw [hw] at hv; rw [h1, hv]
    · rw [h, e3a] at hv
      exact c3 v (hN.alarmed_confirmed v hv)
  ·
    intro hv
    rw [f_not, node2, msgNode_notified] at hv
    rw [f_conf]
    split at hv
    · simp only [Bool.or_eq_true] at hv
      rcases hv with hv | hv
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hv
        rw [c3 w hw]; rfl
      · rw [node1, subNode_notified] at hv
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hN.notified_confirmed hv)
        rw [c3 w hw]; rfl
    · rw [node1, subNode_notified] at hv
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hN.notified_confirmed hv)
      rw [c3 w hw]; rfl
  ·
    intro s hs
    rw [f_subs] at hs
    rcases hsub with h | ⟨j, v, sig, share, -, -, hv, h⟩
    · rw [h] at hs; exact hN.submits_ok s hs
    · rw [h] at hs
      rcases List.mem_cons.1 hs with rfl | hs
      · simp only [ACImplementation.submitValid, Bool.and_eq_true,
          decide_eq_true_eq] at hv
        exact ⟨hv.1.1, hv.1.2, hv.2⟩
      · exact hN.submits_ok s hs
  ·
    rw [f_subs]
    rcases hsub with h | ⟨j, v, sig, share, -, hs, -, h⟩
    · rw [h]; exact hN.submits_nodup
    · rw [h, List.map_cons, List.nodup_cons]
      refine ⟨?_, hN.submits_nodup⟩
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨t, ht, he⟩ := hm
      simp only [Prod.mk.injEq] at he
      exact (hasSubmit_false_iff _ _ _).1 hs t ht he
  · exact hfo
  · exact hfn
  ·
    intro hd
    rw [f_ful, ← e4f]
    rw [f_det] at hd
    rcases hdet with ⟨v1, c1, v2, c2, r, -, -, h⟩ | ⟨h, h'⟩
    · rw [h] at hd; cases hd
    · rw [h'] at hd; exact h hd
  ·
    intro F hF
    rw [f_det] at hF
    rcases hdet with ⟨v1, c1, v2, c2, r, -, hf, h⟩ | ⟨-, h⟩
    · rw [h] at hF
      obtain rfl := Option.some.inj hF
      obtain ⟨hne, h1, h2⟩ := hpair v1 c1 v2 c2 r hf
      exact culprits_detOk crypto hinv hI v1 v2 c1 c2 hne h1 h2
    · rw [h, e4d] at hF
      exact hN.detected_ok F hF
  ·
    intro F hF
    rw [f_det] at hF
    rcases hdet with ⟨v1, c1, v2, c2, r, -, hf, h⟩ | ⟨-, h⟩
    · rw [h] at hF
      obtain rfl := Option.some.inj hF
      obtain ⟨hne, h1, h2⟩ := hpair v1 c1 v2 c2 r hf
      exact culprits_check codec _ _ v1 v2 c1 c2 hne h1 h2
    · rw [h, e4d] at hF
      exact hN.detected_check F hF
  ·
    intro v hc hs
    rw [f_conf] at hc
    rw [f_sub, ← e2s] at hs
    rw [f_subs]
    rcases hconf with ⟨w, -, hw, -⟩ | ⟨hnot, h, -⟩
    · rw [hw] at hc; cases hc
    · rw [h] at hc
      have : ¬ ABCCommon.quorum (node2 codec n i).params.size ≤
          ACImplementation.count (node2 codec n i).submits v :=
        fun hq => hnot ⟨v, hs, hc, hq⟩
      rw [e2p, hsize] at this
      omega
  ·
    intro v hc
    rw [f_conf] at hc
    rw [f_subs]
    rcases hconf with ⟨w, ⟨-, -, hq⟩, hw, -⟩ | ⟨-, h, -⟩
    · rw [hw] at hc
      obtain rfl := Option.some.inj hc
      rw [e2p, hsize] at hq
      exact hq
    · rw [h, e2c] at hc
      rcases hsub with h' | ⟨j, w, sig, share, hc', -, -, -⟩
      · rw [h']; exact hN.count_ge v hc
      · rw [hc] at hc'; cases hc'
  ·
    intro v hc ha l hl
    rw [f_conf] at hc
    rw [f_al] at ha
    rw [f_lig, ← e3l] at hl
    rcases hal with ⟨w, -, -, -, hw⟩ | ⟨hnot, h⟩
    · rw [hw] at ha; cases ha
    · rw [h] at ha
      have hany : ((node3 codec n i).lights.any fun l => l.1 != v) = false := by
        cases hh : ((node3 codec n i).lights.any fun l => l.1 != v)
        · rfl
        · exact absurd ⟨v, hc, ha, hh⟩ hnot
      simp only [List.any_eq_false, bne_iff_ne, ne_eq, not_not] at hany
      exact hany l hl
  ·
    intro v hv
    rw [f_light] at hv
    rcases hconf with ⟨w, ⟨-, h2, -⟩, -, hl⟩ | ⟨-, -, hl⟩
    · rw [hl] at hv
      split_ifs at hv with hsome
      · obtain rfl := Option.some.inj hv
        obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.1 hsome
        have hvt := Network.combine_verifyThreshold _ _ _ _ _ _ hts
        have := ABCLemmas.combined_of_verifyThreshold _ _ _ _ _ hvt
        rw [this] at hvt
        exact hvt
      · rw [e2l] at hv
        exact hN.light_ok v hv
    · rw [hl, e2l] at hv
      exact hN.light_ok v hv

end Async.ACRemoveNetwork
