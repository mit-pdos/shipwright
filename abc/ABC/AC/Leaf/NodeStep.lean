import ABC.AC.Leaf.Invariant
import ABC.AC.Leaf.Count

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.ACRemoveNetwork

section

variable {Nonce : Type} (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes Message) (st : Network.State Node) (ctx : ACAPI.Context)
  (evt : Event)

noncomputable abbrev inpAt : AInput := ABCLemmas.inp crypto st ctx evt

theorem inp_verifyThreshold (n : Node) :
    (ninp n (inpAt crypto st ctx evt)).sys.threshold.verifyThreshold =
    Network.verifyThreshold crypto (Network.honestNodes st.nodes)
      st.sched.shared := rfl
theorem inp_ctx : (inpAt crypto st ctx evt).ctx = ctx := rfl
theorem inp_env : (inpAt crypto st ctx evt).env = ∅ := rfl

end

theorem submitValid_node {Nonce : Type} (crypto : Cryptosystem Nonce)
    (hon : List Bool) (signed shared : Finset Envelope)
    (codec : Codec.Bytes Message) (size : Nat) (j : NodeID) (v : ByteArray)
    (esigs : List ByteArray) (hle : size ≤ hon.length) :
    ACImplementation.submitValid codec
      (EnumeratedNetwork.nodeVerify crypto.toCryptosystem hon signed)
      (Network.nodeVerifyShare crypto hon shared) size j v esigs =
    ACImplementation.submitValid codec (Network.verify crypto hon signed)
      (Network.verifyShare crypto hon shared) size j v esigs := by
  unfold ACImplementation.submitValid
  rcases esigs with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · rfl
  · rfl
  · by_cases hj : j < size
    · have hj' : j < hon.length := Nat.lt_of_lt_of_le hj hle
      simp [hj, EnumeratedNetwork.nodeVerify, Network.nodeVerifyShare, hj']
    · simp [hj]
  · rfl

theorem fullValid_node {Nonce : Type} (crypto : Cryptosystem Nonce)
    (hon : List Bool) (signed : Finset Envelope)
    (codec : Codec.Bytes Message) (size : Nat) (v : ByteArray)
    (c : List (NodeID × ByteArray)) (hle : size ≤ hon.length) :
    ACImplementation.fullValid codec
      (EnumeratedNetwork.nodeVerify crypto.toCryptosystem hon signed) size v c =
    ACImplementation.fullValid codec (Network.verify crypto hon signed) size v
      c := by
  unfold ACImplementation.fullValid
  congr 1
  induction c with
  | nil => rfl
  | cons p r ih =>
    simp only [List.all_cons, ih]
    congr 1
    by_cases hp : p.1 < size
    · have : p.1 < hon.length := Nat.lt_of_lt_of_le hp hle
      simp [hp, EnumeratedNetwork.nodeVerify, this]
    · simp [hp]

theorem checkCulprit_node {Nonce : Type} (crypto : Cryptosystem Nonce)
    (hon : List Bool) (signed : Finset Envelope)
    (codec : Codec.Bytes Message) (size j : Nat) (pf : ByteArray)
    (hle : size ≤ hon.length) : ACImplementation.checkCulprit codec
      (EnumeratedNetwork.nodeVerify crypto.toCryptosystem hon signed) size j
        pf =
    ACImplementation.checkCulprit codec (Network.verify crypto hon signed) size
      j pf := by
  unfold ACImplementation.checkCulprit
  split
  · by_cases hj : j < size
    · have hj' : j < hon.length := Nat.lt_of_lt_of_le hj hle
      simp [hj, EnumeratedNetwork.nodeVerify, hj']
    · simp [hj]
  · rfl

theorem ninp_inp {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} {codec : Codec.Bytes Message}
    {params : List (Option ACAPI.Parameters)} {st : Network.State Node}
    (hI : Invar crypto addr codec params st) {dest : NodeID} {n : Node}
    (hn : HonestNode st.nodes dest n) (ctx : ACAPI.Context) (evt : Event) :
    ninp n (inpAt crypto st ctx evt) =
      { sys := Network.nodeProcedures crypto n.params.dir
          (Network.honestNodes st.nodes) st.sched.signed st.sched.shared,
        env := ∅, ctx := ctx, evt := evt } := by
  obtain ⟨hd, hz, -⟩ := hI.params_eq dest n hn
  have h := Network.procedures_atNodes crypto (Network.honestNodes st.nodes)
    st.sched.signed st.sched.shared n.params.dir hd.symm (by
      show n.params.size = _
      rw [hz, ← hI.length]; simp [Network.honestNodes])
  simp only [ninp, inpAt, ABCLemmas.inp, Async.Runtime.Input.atNodes, h]

theorem size_le_hon {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} {codec : Codec.Bytes Message}
    {params : List (Option ACAPI.Parameters)} {st : Network.State Node}
    (hI : Invar crypto addr codec params st) {dest : NodeID} {n : Node}
    (hn : HonestNode st.nodes dest n) :
    n.params.size ≤ (Network.honestNodes st.nodes).length := by
  rw [(hI.params_eq dest n hn).2.1, ← hI.length]; simp [Network.honestNodes]

theorem inp_combine {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} {codec : Codec.Bytes Message}
    {params : List (Option ACAPI.Parameters)} {st : Network.State Node}
    (hI : Invar crypto addr codec params st) {dest : NodeID} {n : Node}
    (hn : HonestNode st.nodes dest n) (ctx : ACAPI.Context) (evt : Event) :
    (ninp n (inpAt crypto st ctx evt)).sys.threshold.combine =
    Network.combine crypto (Network.honestNodes st.nodes) st.sched.shared := by
  rw [ninp_inp hI hn]; rfl

theorem inp_submitValid {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} {codec : Codec.Bytes Message}
    {params : List (Option ACAPI.Parameters)} {st : Network.State Node}
    (hI : Invar crypto addr codec params st) {dest : NodeID} {n : Node}
    (hn : HonestNode st.nodes dest n) (ctx : ACAPI.Context) (evt : Event)
    (j : NodeID) (v : ByteArray) (esigs : List ByteArray) :
    ACImplementation.submitValid codec
      (ninp n (inpAt crypto st ctx evt)).sys.verify
      (ninp n (inpAt crypto st ctx evt)).sys.threshold.verifyShare
      n.params.size j v esigs = ACImplementation.submitValid codec
      (Network.verify crypto (Network.honestNodes st.nodes) st.sched.signed)
      (Network.verifyShare crypto (Network.honestNodes st.nodes)
        st.sched.shared) n.params.size j v esigs := by
  rw [ninp_inp hI hn]
  exact submitValid_node crypto _ _ _ codec _ j v esigs (size_le_hon hI hn)

theorem inp_fullValid {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} {codec : Codec.Bytes Message}
    {params : List (Option ACAPI.Parameters)} {st : Network.State Node}
    (hI : Invar crypto addr codec params st) {dest : NodeID} {n : Node}
    (hn : HonestNode st.nodes dest n) (ctx : ACAPI.Context) (evt : Event)
    (v : ByteArray) (c : List (NodeID × ByteArray)) :
    ACImplementation.fullValid codec
      (ninp n (inpAt crypto st ctx evt)).sys.verify
      n.params.size v c = ACImplementation.fullValid codec
      (Network.verify crypto (Network.honestNodes st.nodes) st.sched.signed)
      n.params.size v c := by
  rw [ninp_inp hI hn]
  exact fullValid_node crypto _ _ codec _ v c (size_le_hon hI hn)

theorem subNode_some (n : Node) (ctx : ACAPI.Context) (w : ByteArray)
    (h : n.submitted = some w) : (subNode n ctx).submitted = some w := by
  rw [subNode_submitted, h]

theorem subNode_cases (n : Node) (ctx : ACAPI.Context) (v : ByteArray)
    (h : (subNode n ctx).submitted = some v) :
    n.submitted = some v ∨ (n.submitted = none ∧ ctx.submit () = some v) := by
  rw [subNode_submitted] at h
  cases hs : n.submitted <;> cases hc : ctx.submit () <;> simp_all

theorem subNode_none (n : Node) (ctx : ACAPI.Context)
    (h : (subNode n ctx).submitted = none) : n.submitted = none := by
  rw [subNode_submitted] at h
  cases hs : n.submitted <;> cases hc : ctx.submit () <;> simp_all

theorem mem_buf (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign)
    (hshare : i.sys.threshold.signShare = Network.signShare)
    (henv : i.env = ∅) (tx : Network.Transmission)
    (htx : tx ∈ (handler codec n i).2) :
    (∃ v d, n.submitted = none ∧ i.ctx.submit () = some v ∧
      tx = subTx codec n.params.dir n.params.id v d) ∨ tx.sigs = [] := by
  rw [handler_snd codec n i htr hsign hshare, henv] at htx
  simp only [Finset.empty_union, Finset.mem_union] at htx
  rcases htx with (h | h) | h
  · left
    unfold subBuf at h
    cases hs : n.submitted <;> cases hc : i.ctx.submit () <;>
      simp only [hs, hc, Finset.notMem_empty] at h
    simp only [Finset.mem_image, Finset.mem_range] at h
    obtain ⟨d, -, rfl⟩ := h
    exact ⟨_, d, rfl, rfl, rfl⟩
  · right
    unfold confBuf at h
    split at h
    · split_ifs at h
      · simp only [Finset.mem_union, ABCLemmas.mem_sendTo] at h
        rcases h with h | ⟨-, rfl⟩
        · split at h
          · simp only [Finset.mem_image] at h
            obtain ⟨d, -, rfl⟩ := h
            rfl
          · simp at h
        · rfl
      · simp at h
    · simp at h
  · right
    unfold alarmBuf at h
    split at h
    · split_ifs at h
      · simp only [Finset.mem_image] at h
        obtain ⟨d, -, rfl⟩ := h
        rfl
      · simp at h
    · simp at h

theorem subTx_mem (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign)
    (hshare : i.sys.threshold.signShare = Network.signShare)
    (v : ByteArray) (hs : n.submitted = none) (hc : i.ctx.submit () = some v)
    (d : NodeID) (hd : d < n.params.size) :
    subTx codec n.params.dir n.params.id v d ∈ (handler codec n i).2 := by
  rw [handler_snd codec n i htr hsign hshare]
  simp only [Finset.mem_union]
  right; left; left
  unfold subBuf
  simp only [hs, hc, Finset.mem_image, Finset.mem_range]
  exact ⟨d, hd, rfl⟩

theorem wakeTx_mem (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign)
    (hshare : i.sys.threshold.signShare = Network.signShare)
    (v : ByteArray) (hc : ConfCond (node2 codec n i) v)
    (hlt : n.params.id < n.params.size) :
    wakeTx codec n.params.dir n.params.id ∈ (handler codec n i).2 := by
  rw [handler_snd codec n i htr hsign hshare]
  simp only [Finset.mem_union]
  right; left; right
  unfold confBuf
  obtain ⟨h1, h2, h3⟩ := hc
  rw [node2_params] at h3
  simp only [h1, h2, Option.isNone_none, h3, decide_true, Bool.and_self,
    ↓reduceIte, Finset.mem_union, ABCLemmas.mem_sendTo, node2_params]
  exact Or.inr ⟨hlt, rfl⟩

theorem lightTx_mem (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign)
    (hshare : i.sys.threshold.signShare = Network.signShare)
    (v ts : ByteArray) (hc : ConfCond (node2 codec n i) v)
    (hcomb : (ninp n i).sys.threshold.combine (codec.enc (.target v))
      (ACImplementation.sharesOf (node2 codec n i).submits v) = some ts)
    (d : NodeID) (hd : d < n.params.size) :
    lightTx codec n.params.dir v ts d ∈ (handler codec n i).2 := by
  rw [handler_snd codec n i htr hsign hshare]
  simp only [Finset.mem_union]
  right; left; right
  unfold confBuf
  obtain ⟨h1, h2, h3⟩ := hc
  rw [node2_params] at h3
  simp only [h1, h2, Option.isNone_none, h3, decide_true, Bool.and_self,
    ↓reduceIte, Finset.mem_union, hcomb, Finset.mem_image, Finset.mem_range,
    node2_params]
  left; exact ⟨d, hd, rfl⟩

theorem fullTx_mem (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign)
    (hshare : i.sys.threshold.signShare = Network.signShare)
    (v : ByteArray) (h1 : (node3 codec n i).confirmed = some v)
    (h2 : (node3 codec n i).alarmed = none)
    (h3 : ((node3 codec n i).lights.any fun l => l.1 != v) = true)
    (d : NodeID) (hd : d < n.params.size) : fullTx codec n.params.dir v
        (ACImplementation.certOf (node3 codec n i).submits v) d ∈
      (handler codec n i).2 := by
  rw [handler_snd codec n i htr hsign hshare]
  simp only [Finset.mem_union]
  right; right
  unfold alarmBuf
  simp only [h1, h2, Option.isNone_none, h3, Bool.and_self, ↓reduceIte,
    Finset.mem_image, Finset.mem_range, node3_params]
  exact ⟨d, hd, rfl⟩

theorem deliver_submit {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    {params : List (Option ACAPI.Parameters)}
    (st : Network.State Node) (hI : Invar crypto addr codec params st)
    {dest : NodeID} (ctx : ACAPI.Context) (n : Node)
    (hn : HonestNode st.nodes dest n) (j : NodeID)
    (v : ByteArray) (n1 n2 : Nonce) (hc : n.confirmed = none)
    (hs : ACImplementation.hasSubmit n.submits j v = false)
    (hj : j < n.params.size)
    (hsg : Envelope.mk j (codec.enc (.submit j v)) ∈ st.sched.signed)
    (hsh : Envelope.mk j (codec.enc (.target v)) ∈ st.sched.shared) :
    ACImplementation.hasSubmit
      (handler codec n (inpAt crypto st ctx (.message (codec.enc (.submit j v))
        [crypto.sig (j, codec.enc (.submit j v), n1),
          crypto.share (j, codec.enc (.target v), n2)]))).1.submits j v =
      true := by
  rw [step_submits]
  simp only [node2, node1, msgNode]
  rw [ninp_inp hI hn]
  simp only [ACImplementation.handleMessage, ABCLemmas.dec_enc hinv, inp_ctx]
  generalize hN : (if n.confirmed.isSome = true then
    { subNode n ctx with notified := true } else subNode n ctx) = N
  have hNs : N.submits = n.submits ∧ N.confirmed = n.confirmed ∧
      N.params = n.params := by
    subst hN
    split_ifs <;> exact ⟨subNode_submits n ctx, subNode_confirmed n ctx,
          subNode_params n ctx⟩
  unfold ACImplementation.keepSubmit
  rw [hNs.1, hNs.2.1, hNs.2.2, hc, hs]
  have hv : ACImplementation.submitValid codec
      (Network.verify crypto (Network.honestNodes st.nodes) st.sched.signed)
      (Network.verifyShare crypto (Network.honestNodes st.nodes)
        st.sched.shared) n.params.size j v
      [crypto.sig (j, codec.enc (.submit j v), n1),
        crypto.share (j, codec.enc (.target v), n2)] = true := by
    simp only [ACImplementation.submitValid, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨hj, verify_of_mem crypto _ _ _ _ _ hsg⟩,
      verifyShare_of_mem crypto _ _ _ _ _ hsh⟩
  rw [← submitValid_node crypto _ _ _ codec _ j v _ (size_le_hon hI hn)] at hv
  simp only [Option.isNone_none, Bool.not_false, Bool.true_and,
    Network.nodeProcedures] at hv ⊢
  rw [ite_eq_left hv]
  simp [ACImplementation.hasSubmit]

theorem deliver_light {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    {params : List (Option ACAPI.Parameters)}
    (st : Network.State Node) (hI : Invar crypto addr codec params st)
    {dest : NodeID} (ctx : ACAPI.Context) (n : Node)
    (hn : HonestNode st.nodes dest n)
    (v ts : ByteArray) (ha : n.alarmed = none) (hl : ∀ l ∈ n.lights, l.1 ≠ v)
    (hv : Network.verifyThreshold crypto (Network.honestNodes st.nodes)
      st.sched.shared (codec.enc (.target v)) ts () = true) :
    (v, ts) ∈ (handler codec n (inpAt crypto st ctx
      (.message (codec.enc (.light v ts)) []))).1.lights := by
  rw [step_lights]
  simp only [node2, node1, msgNode]
  rw [ninp_inp hI hn]
  simp only [ACImplementation.handleMessage, ABCLemmas.dec_enc hinv, inp_ctx]
  generalize hN : (if n.confirmed.isSome = true then
    { subNode n ctx with notified := true } else subNode n ctx) = N
  have hNs : N.lights = n.lights ∧ N.alarmed = n.alarmed := by
    subst hN
    split_ifs <;> exact ⟨subNode_lights n ctx, subNode_alarmed n ctx⟩
  unfold ACImplementation.keepLight
  rw [hNs.1, hNs.2, ha]
  have hany : (n.lights.any fun l => l.1 == v) = false := by
    simp only [List.any_eq_false, beq_iff_eq]
    exact hl
  simp only [Option.isNone_none, hany, Bool.not_false, Bool.true_and,
    Network.nodeProcedures, hv, ↓reduceIte]
  simp

theorem deliver_full {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    {params : List (Option ACAPI.Parameters)}
    (st : Network.State Node) (hI : Invar crypto addr codec params st)
    {dest : NodeID} (ctx : ACAPI.Context) (n : Node)
    (hn : HonestNode st.nodes dest n)
    (v : ByteArray) (c : List (NodeID × ByteArray)) (hd : n.detected = none)
    (hf : ∀ f ∈ n.fulls, f.1 ≠ v) (hv : ACImplementation.fullValid codec
      (Network.verify crypto (Network.honestNodes st.nodes) st.sched.signed)
      n.params.size v c = true) : (v, c) ∈ (handler codec n (inpAt crypto st ctx
      (.message (codec.enc (.full v c)) []))).1.fulls := by
  rw [step_fulls]
  simp only [node2, node1, msgNode]
  rw [ninp_inp hI hn]
  simp only [ACImplementation.handleMessage, ABCLemmas.dec_enc hinv, inp_ctx]
  generalize hN : (if n.confirmed.isSome = true then
    { subNode n ctx with notified := true } else subNode n ctx) = N
  have hNs : N.fulls = n.fulls ∧ N.detected = n.detected ∧
      N.params = n.params := by
    subst hN
    split_ifs <;>
      exact ⟨subNode_fulls n ctx, subNode_detected n ctx, subNode_params n ctx⟩
  unfold ACImplementation.keepFull
  rw [hNs.1, hNs.2.1, hNs.2.2, hd]
  have hany : (n.fulls.any fun f => f.1 == v) = false := by
    simp only [List.any_eq_false, beq_iff_eq]
    exact hf
  rw [← fullValid_node crypto _ _ codec _ v c (size_le_hon hI hn)] at hv
  simp only [Option.isNone_none, hany, Bool.not_false, Bool.true_and,
    Network.nodeProcedures, hv, ↓reduceIte]
  simp

end Async.ACRemoveNetwork
