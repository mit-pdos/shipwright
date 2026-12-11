import ABC.AC.Leaf.Step
import ABC.AC.Spec

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.ACRemoveNetwork

def submitEvent (codec : Codec.Bytes Message) (j : NodeID) (v : ByteArray)
    (i : NodeID) : Network.MessageEvent :=
  { dest := i, src := j, msg := codec.enc (.submit j v),
    sigs := [.sig (codec.enc (.submit j v)), .share (codec.enc (.target v))] }

def wakeEvent (codec : Codec.Bytes Message) (i : NodeID) :
    Network.MessageEvent :=
  { dest := i, src := i, msg := codec.enc .wake, sigs := [] }

def lightEvent {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (j : NodeID) (v : ByteArray) (i : NodeID) :
    Network.MessageEvent :=
  { dest := i, src := j,
    msg := codec.enc (.light v (crypto.combined (codec.enc (.target v)))),
    sigs := [] }

def fullEvent (codec : Codec.Bytes Message) (j : NodeID) (v : ByteArray)
    (cert : List (NodeID × ByteArray)) (k : NodeID) : Network.MessageEvent :=
  { dest := k, src := j, msg := codec.enc (.full v cert), sigs := [] }

def DetOk (hon : List Bool) (F : List (NodeID × ByteArray)) : Prop :=
  (F.map Prod.fst).Nodup ∧ (∀ j ∈ F.map Prod.fst, hon[j]? = some false) ∧
    2 * ABCCommon.quorum hon.length ≤ F.length + hon.length

def SubmitOk {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (size : Nat) (hon : List Bool)
    (signed shared : Finset Envelope) (s : ACImplementation.Submit) : Prop :=
  s.signer < size ∧ Network.verify crypto hon signed s.signer
      (codec.enc (.submit s.signer s.value)) s.sig () = true ∧
    Network.verifyShare crypto hon shared s.signer
      (codec.enc (.target s.value)) s.share () = true

structure NodeOk {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (size : Nat) (hon : List Bool)
    (signed shared : Finset Envelope) (n : Node) : Prop where
  confirmed_submitted : ∀ v, n.confirmed = some v → n.submitted = some v
  light_confirmed : ∀ v, n.light = some v → n.confirmed = some v
  alarmed_confirmed : ∀ v, n.alarmed = some v → n.confirmed = some v
  notified_confirmed : n.notified = true → n.confirmed.isSome = true
  submits_ok : ∀ s ∈ n.submits, SubmitOk crypto codec size hon signed shared s
  submits_nodup : (n.submits.map fun s => (s.signer, s.value)).Nodup
  fulls_ok : ∀ f ∈ n.fulls, ACImplementation.fullValid codec
    (Network.verify crypto hon signed) size f.1 f.2 = true
  fulls_nodup : (n.fulls.map Prod.fst).Nodup
  fulls_le : n.detected = none → n.fulls.length ≤ 1
  detected_ok : ∀ F, n.detected = some F → DetOk hon F
  detected_check : ∀ F, n.detected = some F → ∀ jp ∈ F,
    ACImplementation.checkCulprit codec (Network.verify crypto hon signed) size
      jp.1 jp.2 = true
  count_lt : ∀ v, n.confirmed = none → n.submitted = some v →
    ACImplementation.count n.submits v < ABCCommon.quorum size
  count_ge : ∀ v, n.confirmed = some v →
    ABCCommon.quorum size ≤ ACImplementation.count n.submits v
  lights_eq : ∀ v, n.confirmed = some v → n.alarmed = none →
    ∀ l ∈ n.lights, l.1 = v
  light_ok : ∀ v, n.light = some v →
    Network.verifyThreshold crypto hon shared (codec.enc (.target v))
      (crypto.combined (codec.enc (.target v))) () = true

structure Invar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes Message) (params : List (Option ACAPI.Parameters))
    (st : Network.State Node) : Prop where
  length : st.nodes.length = params.length
  params_eq : ∀ i n, HonestNode st.nodes i n →
    n.params.dir.dir = crypto.directory addr ∧
      n.params.size = params.length ∧ n.params.id = i
  signed : ∀ i m n, Envelope.mk i m ∈ st.sched.signed →
    HonestNode st.nodes i n →
    ∃ v, n.submitted = some v ∧ m = codec.enc (.submit i v)
  submitted : ∀ i n v, HonestNode st.nodes i n → n.submitted = some v →
    Envelope.mk i (codec.enc (.submit i v)) ∈ st.sched.signed ∧
    Envelope.mk i (codec.enc (.target v)) ∈ st.sched.shared
  nodes : ∀ i n, HonestNode st.nodes i n →
    NodeOk crypto codec params.length (Network.honestNodes st.nodes)
      st.sched.signed st.sched.shared n
  pendSubmit : ∀ j nj v i ni, HonestNode st.nodes j nj →
    nj.submitted = some v → HonestNode st.nodes i ni → ni.confirmed = none →
    ACImplementation.hasSubmit ni.submits j v = false →
    submitEvent codec j v i ∈ st.sched.pendingm
  pendWake : ∀ i ni, HonestNode st.nodes i ni → ni.confirmed.isSome = true →
    ni.notified = false → wakeEvent codec i ∈ st.sched.pendingm
  pendLight : ∀ j nj v i ni, HonestNode st.nodes j nj → nj.light = some v →
    HonestNode st.nodes i ni → ni.alarmed = none → (∀ l ∈ ni.lights, l.1 ≠ v) →
    lightEvent crypto codec j v i ∈ st.sched.pendingm
  pendFull : ∀ j nj v k nk, HonestNode st.nodes j nj → nj.alarmed = some v →
    HonestNode st.nodes k nk → nk.detected = none →
    (∀ f ∈ nk.fulls, f.1 ≠ v) →
    fullEvent codec j v (ACImplementation.certOf nj.submits v) k ∈
      st.sched.pendingm

theorem fullValid_mono (codec : Codec.Bytes Message)
    {vf vf' : Async.NodeRuntime.Verifier}
    (h : ∀ j m s, vf j m s () = true → vf' j m s () = true) (size : Nat)
    (v : ByteArray) (c : List (NodeID × ByteArray))
    (hv : ACImplementation.fullValid codec vf size v c = true) :
    ACImplementation.fullValid codec vf' size v c = true := by
  unfold ACImplementation.fullValid at hv ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hv ⊢
  refine ⟨hv.1, fun p hp => ?_⟩
  have := hv.2 p hp
  exact ⟨this.1, h _ _ _ this.2⟩

theorem checkCulprit_mono (codec : Codec.Bytes Message)
    {vf vf' : Async.NodeRuntime.Verifier}
    (h : ∀ j m s, vf j m s () = true → vf' j m s () = true) (size j : Nat)
    (pf : ByteArray)
    (hv : ACImplementation.checkCulprit codec vf size j pf = true) :
    ACImplementation.checkCulprit codec vf' size j pf = true := by
  unfold ACImplementation.checkCulprit at hv ⊢
  split at hv
  · simp only [Bool.and_eq_true] at hv ⊢
    exact ⟨⟨⟨hv.1.1.1, hv.1.1.2⟩, h _ _ _ hv.1.2⟩, h _ _ _ hv.2⟩
  · cases hv

theorem NodeOk.mono {Nonce : Type} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes Message} {size : Nat} {hon : List Bool}
    {signed shared signed' shared' : Finset Envelope} {n : Node}
    (h1 : signed ⊆ signed') (h2 : shared ⊆ shared')
    (h : NodeOk crypto codec size hon signed shared n) :
    NodeOk crypto codec size hon signed' shared' n := by
  have hv : ∀ j m s, Network.verify crypto hon signed j m s () = true →
      Network.verify crypto hon signed' j m s () = true :=
    fun j m s => ABCLemmas.verify_mono crypto hon h1 j m s
  refine ⟨h.confirmed_submitted, h.light_confirmed, h.alarmed_confirmed,
    h.notified_confirmed, ?_, h.submits_nodup, ?_, h.fulls_nodup, h.fulls_le,
    h.detected_ok, ?_, h.count_lt, h.count_ge, h.lights_eq, ?_⟩
  · intro s hs
    obtain ⟨h1', h2', h3'⟩ := h.submits_ok s hs
    exact
        ⟨h1', hv _ _ _ h2', ABCLemmas.verifyShare_mono crypto hon h2 _ _ _ h3'⟩
  · intro f hf
    exact fullValid_mono codec hv size f.1 f.2 (h.fulls_ok f hf)
  · intro F hF jp hjp
    exact checkCulprit_mono codec hv size jp.1 jp.2
        (h.detected_check F hF jp hjp)
  · intro v hl
    exact ABCLemmas.verifyThreshold_mono crypto hon h2 _ _ (h.light_ok v hl)

theorem hon_true {nodes : List (Option Node)} {j : Nat} :
    (Network.honestNodes nodes)[j]? = some true ↔
      ∃ n, HonestNode nodes j n := by
  unfold Network.honestNodes HonestNode
  simp only [List.getElem?_map]
  cases h : nodes[j]? with
  | none => simp
  | some o => cases o <;> simp

theorem hon_false {nodes : List (Option Node)} {j : Nat} :
    (Network.honestNodes nodes)[j]? = some false ↔ nodes[j]? = some none := by
  unfold Network.honestNodes
  simp only [List.getElem?_map]
  cases h : nodes[j]? with
  | none => simp
  | some o => cases o <;> simp

theorem hon_cases {nodes : List (Option Node)} {j : Nat}
    (hj : j < nodes.length) :
    (∃ n, HonestNode nodes j n) ∨ nodes[j]? = some none := by
  unfold HonestNode
  rw [List.getElem?_eq_getElem hj]
  cases nodes[j] with
  | none => exact Or.inr rfl
  | some n => exact Or.inl ⟨n, rfl⟩

theorem verify_honest {Nonce : Type} (crypto : Cryptosystem Nonce)
    {nodes : List (Option Node)} (signed : Finset Envelope) {j : Nat}
    {nj : Node} (hj : HonestNode nodes j nj) {m s : ByteArray}
    (h : Network.verify crypto (Network.honestNodes nodes) signed j m s () =
      true) : Envelope.mk j m ∈ signed := by
  unfold Network.verify EnumeratedNetwork.verify at h
  simp only [decide_eq_true_eq] at h
  refine h.2 ⟨by simpa [Network.honestNodes] using hj.lt, ?_⟩
  have := hon_true.2 ⟨nj, hj⟩
  simp [getElem!_def, this]

theorem verifyShare_of_mem {Nonce : Type} (crypto : Cryptosystem Nonce)
    (hon : List Bool) (shared : Finset Envelope) (j : Nat) (m : ByteArray)
    (nc : Nonce) (h : Envelope.mk j m ∈ shared) :
    Network.verifyShare crypto hon shared j m (crypto.share (j, m, nc)) () =
      true := by
  unfold Network.verifyShare
  simp only [decide_eq_true_eq]
  exact ⟨⟨nc, rfl⟩, fun _ => h⟩

theorem verify_of_mem {Nonce : Type} (crypto : Cryptosystem Nonce)
    (hon : List Bool) (signed : Finset Envelope) (j : Nat) (m : ByteArray)
    (nc : Nonce) (h : Envelope.mk j m ∈ signed) :
    Network.verify crypto hon signed j m (crypto.sig (j, m, nc)) () = true := by
  unfold Network.verify EnumeratedNetwork.verify
  simp only [decide_eq_true_eq]
  exact ⟨⟨nc, rfl⟩, fun _ => h⟩

end Async.ACRemoveNetwork
