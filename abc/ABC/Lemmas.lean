import Async.Link.Abstract
import Async.Netaux.NodeNetwork
import Async.Pbftaux.Spec.LibraryFacts
import Framework.Std.Program.RuntimeLibrary
import Framework.HonestNodeProof
import Async.Link.Reduction
import Async.Netaux.NetworkAbstractionProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)

namespace Async.ABCLemmas

theorem verifyThreshold_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) {shared shared' : Finset Envelope}
    (hsub : shared ⊆ shared') (msg ts : Network.Message)
    (h : Network.verifyThreshold crypto honest shared msg ts () = true) :
    Network.verifyThreshold crypto honest shared' msg ts () = true := by
  unfold Network.verifyThreshold at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  obtain ⟨hts, S, hcard, hS⟩ := h
  exact ⟨hts, S, hcard, fun i hi =>
    ⟨(hS i hi).1, fun hh => hsub ((hS i hi).2 hh)⟩⟩

theorem verifyShare_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) {shared shared' : Finset Envelope}
    (hsub : shared ⊆ shared') (src : NodeID) (msg s : ByteArray)
    (h : Network.verifyShare crypto honest shared src msg s () = true) :
    Network.verifyShare crypto honest shared' src msg s () = true := by
  unfold Network.verifyShare at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  exact ⟨h.1, fun hh => hsub (h.2 hh)⟩

theorem verify_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) {signed signed' : Finset Envelope}
    (hsub : signed ⊆ signed') (src : NodeID) (msg s : ByteArray)
    (h : Network.verify crypto honest signed src msg s () = true) :
    Network.verify crypto honest signed' src msg s () = true := by
  unfold Network.verify EnumeratedNetwork.verify at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  exact ⟨h.1, fun hh => hsub (h.2 hh)⟩

theorem combined_of_verifyThreshold {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (shared : Finset Envelope) (msg ts : Network.Message)
    (h : Network.verifyThreshold crypto honest shared msg ts () = true) :
    ts = crypto.combined msg := by
  unfold Network.verifyThreshold at h
  simp only [decide_eq_true_eq] at h
  exact h.1

theorem mem_signedFilter {M : Type} (codec : Codec.Bytes M)
    (signed : Finset Envelope) (e : Envelope) :
    e ∈ ProofBuilder.signedFilter codec signed ↔
      e ∈ signed ∧ (codec.dec e.msg).isSome = true := by
  unfold _root_.ProofBuilder.signedFilter
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨e, h, rfl⟩

theorem verify_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (signed : Finset Envelope) (src : NodeID) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.verify crypto honest (ProofBuilder.signedFilter codec signed) src
      msg = Network.verify crypto honest signed src msg := by
  funext s
  ext u
  simp only [Network.verify, EnumeratedNetwork.verify]
  rw [decide_eq_decide]
  simp only [mem_signedFilter, hdec, and_true]

theorem verifyShare_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (src : NodeID) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.verifyShare crypto honest (ProofBuilder.signedFilter codec shared)
      src msg = Network.verifyShare crypto honest shared src msg := by
  funext s
  ext u
  simp only [Network.verifyShare]
  rw [decide_eq_decide]
  simp only [mem_signedFilter, hdec, and_true]

theorem combine_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.combine crypto honest (ProofBuilder.signedFilter codec shared)
      msg = Network.combine crypto honest shared msg := by
  funext shares
  unfold Network.combine
  simp only [verifyShare_signedFilter codec crypto honest shared _ msg hdec]

theorem verifyThreshold_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.verifyThreshold crypto honest
      (ProofBuilder.signedFilter codec shared) msg =
      Network.verifyThreshold crypto honest shared msg := by
  funext ts
  ext u
  simp only [Network.verifyThreshold]
  rw [decide_eq_decide]
  simp only [mem_signedFilter, hdec, and_true]

theorem dec_enc {M : Type} [DecidableEq M] {codec : Codec.Bytes M}
    (hinv : Codec.Invertible codec) (m : M) :
    codec.dec (codec.enc m) = some m := by
  have := hinv m
  simpa [Codec.invertibleFor] using this

theorem enc_injective {M : Type} [DecidableEq M] {codec : Codec.Bytes M}
    (hinv : Codec.Invertible codec) {a b : M}
    (h : codec.enc a = codec.enc b) : a = b := by
  have ha := dec_enc hinv a
  rw [h, dec_enc hinv b] at ha
  exact (Option.some.inj ha).symm

theorem verifyKey_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (signed : Finset Envelope) (pk : Runtime.PublicKey) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.verifyKey crypto honest (ProofBuilder.signedFilter codec signed) pk
      msg = Network.verifyKey crypto honest signed pk msg := by
  funext s
  simp only [Network.verifyKey, EnumeratedNetwork.verifyKey]
  split
  · exact congrFun (verify_signedFilter codec crypto honest signed _ msg hdec) s
  · rfl

theorem verifyShareKey_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (pk : Runtime.PublicKey) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.verifyShareKey crypto honest
      (ProofBuilder.signedFilter codec shared)
      pk msg = Network.verifyShareKey crypto honest shared pk msg := by
  funext s
  simp only [Network.verifyShareKey]
  split
  · exact congrFun (verifyShare_signedFilter codec crypto honest shared _ msg
      hdec) s
  · rfl

theorem combineKey_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.combineKey crypto honest (ProofBuilder.signedFilter codec shared)
      msg = Network.combineKey crypto honest shared msg := by
  funext shares
  simp only [Network.combineKey,
    combine_signedFilter codec crypto honest shared msg hdec]

theorem verifier_verifyKey_signedFilter {M Nonce : Type}
    (codec : Codec.Bytes M) (crypto : Cryptosystem Nonce) (honest : List Bool)
    (signed : Finset Envelope) (d : Runtime.Directory.Indexed) (i : NodeID)
    (msg : Network.Message) (hdec : (codec.dec msg).isSome = true) :
    d.verifier (Network.verifyKey crypto honest
      (ProofBuilder.signedFilter codec signed)) i msg =
      d.verifier (Network.verifyKey crypto honest signed) i msg := by
  funext s
  simp only [Runtime.Directory.Indexed.verifier]
  split
  · rw [verifyKey_signedFilter codec crypto honest signed _ msg hdec]
  · rfl

theorem verifier_verifyShareKey_signedFilter {M Nonce : Type}
    (codec : Codec.Bytes M) (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (d : Runtime.Directory.Indexed) (i : NodeID)
    (msg : Network.Message) (hdec : (codec.dec msg).isSome = true) :
    d.verifier (Network.verifyShareKey crypto honest
      (ProofBuilder.signedFilter codec shared)) i msg =
      d.verifier (Network.verifyShareKey crypto honest shared) i msg := by
  funext s
  simp only [Runtime.Directory.Indexed.verifier]
  split
  · rw [verifyShareKey_signedFilter codec crypto honest shared _ msg hdec]
  · rfl

theorem combiner_combineKey_signedFilter {M Nonce : Type}
    (codec : Codec.Bytes M) (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (d : Runtime.Directory.Indexed)
    (msg : Network.Message) (hdec : (codec.dec msg).isSome = true) :
    Async.NodeRuntime.combiner d (Network.combineKey crypto honest
      (ProofBuilder.signedFilter codec shared)) msg =
      Async.NodeRuntime.combiner d (Network.combineKey crypto honest shared)
        msg := by
  funext shares
  simp only [Async.NodeRuntime.combiner,
    combineKey_signedFilter codec crypto honest shared msg hdec]

def sendTo (d : Runtime.Directory.Indexed) (k : NodeID) (msg : Network.Message)
    (sigs : List LazySignature) : Network.Buffer :=
  if k < d.size then {⟨d.address! k, msg, sigs⟩} else ∅

theorem transmitter_sendTo (d : Runtime.Directory.Indexed)
    (env : Network.Buffer)
    (k : NodeID) (msg : Network.Message) (sigs : List LazySignature) :
    d.transmitter Network.transmit env k msg sigs =
      env ∪ sendTo d k msg sigs := by
  simp only [Runtime.Directory.Indexed.transmitter, sendTo,
    Runtime.Directory.Indexed.size, Runtime.Directory.Indexed.address!]
  by_cases h : k < d.entries.size
  · simp only [h, ↓reduceDIte, ↓reduceIte, Network.transmit,
      getElem!_pos d.entries k h]
  · simp only [h, ↓reduceDIte, ↓reduceIte, Finset.union_empty]

theorem mem_sendTo {d : Runtime.Directory.Indexed} {k : NodeID}
    {msg : Network.Message} {sigs : List LazySignature}
    {tx : Network.Transmission} :
    tx ∈ sendTo d k msg sigs ↔ k < d.size ∧ tx = ⟨d.address! k, msg, sigs⟩ := by
  unfold sendTo
  split <;> simp_all

theorem transmitAll_image (d : Runtime.Directory.Indexed) (env : Network.Buffer)
    (msg : Network.Message) (sigs : List LazySignature) :
    RuntimeLibrary.transmitAll (d.transmitter Network.transmit) env msg sigs
      d.size = env ∪ (Finset.range d.size).image (fun k =>
        ({ dest := d.address! k, msg := msg, sigs := sigs } :
          Network.Transmission)) :=
  LibraryFacts.transmitAll_node d env msg sigs d.size (Nat.le_refl _)

theorem honestNode_set {N : Type} {nodes : List (Option N)} {dest i : Nat}
    {n' m : N} (hd : dest < nodes.length) :
    HonestNode (nodes.set dest (some n')) i m ↔
      (i = dest ∧ m = n') ∨ (i ≠ dest ∧ HonestNode nodes i m) := by
  unfold HonestNode
  rw [List.getElem?_set]
  by_cases h : dest = i
  · subst h
    simp only [hd, ↓reduceIte, Option.some.injEq, true_and, ne_eq,
      not_true_eq_false, false_and, or_false]
    exact eq_comm
  · simp only [h, ↓reduceIte, ne_eq]
    constructor
    · intro hx; exact Or.inr ⟨fun e => h e.symm, hx⟩
    · rintro (⟨rfl, -⟩ | ⟨-, hx⟩)
      · exact absurd rfl h
      · exact hx

theorem honest_set {N : Type} {nodes : List (Option N)} {dest : Nat} {n n' : N}
    (hn : HonestNode nodes dest n) :
    Network.honestNodes (nodes.set dest (some n')) =
      Network.honestNodes nodes := by
  have hd := hn.lt
  unfold Network.honestNodes
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_map, List.getElem?_set]
  by_cases h : dest = k
  · subst h
    unfold HonestNode at hn
    rw [List.getElem?_eq_getElem hd] at hn
    simp [hn, hd]
  · simp [h]

noncomputable def inp {N C Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : Network.State N) (ctx : C) (evt : Event) :
    Async.Runtime.Input Network.Buffer C LazySignature :=
  { sys := Network.procedures crypto (Network.honestNodes st.nodes)
      st.sched.signed st.sched.shared,
    env := ∅, ctx := ctx, evt := evt }

theorem nextState_ok {N C Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (handle : Network.Handler N C Nonce) (st : Network.State N) (dest : NodeID)
    (ctx : C) (l : Network.LocalTransition Nonce) (n : N)
    (hn : HonestNode st.nodes dest n) :
    Network.nextState crypto addr handle st (.local_ dest ctx l) =
      { sched := Network.schedTransmit crypto addr
          (Network.schedHandle st.sched (.local_ dest ctx l))
          (handle n (inp crypto st ctx
            (Network.transitionEvent crypto (.local_ dest ctx l)))).2 dest,
        nodes := st.nodes.set dest (some (handle n (inp crypto st ctx
            (Network.transitionEvent crypto (.local_ dest ctx l)))).1) } := by
  have hok : Network.TransitionOk st (.local_ dest ctx l) := ⟨hn.lt, hn.isSome⟩
  unfold Network.nextState
  have hg : ∀ h, st.nodes[dest]!.get h = n := fun h =>
    HonestNode.get hn ⟨hn.lt, h⟩
  simp only [not_not.mpr hok, ↓reduceDIte, hg]
  rfl

theorem sched_signed {C Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} (sched : Network.Schedule)
    (tr : Network.Transition C Nonce) (buf : Network.Buffer) (d : NodeID) :
    (Network.schedTransmit crypto addr (Network.schedHandle sched tr)
      buf d).signed = sched.signed ∪ Network.sealMessages buf d := by
  unfold Network.schedTransmit Network.schedHandle
  split <;> rfl

theorem sched_shared {C Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} (sched : Network.Schedule)
    (tr : Network.Transition C Nonce) (buf : Network.Buffer) (d : NodeID) :
    (Network.schedTransmit crypto addr (Network.schedHandle sched tr)
      buf d).shared = sched.shared ∪ Network.sealShares buf d := by
  unfold Network.schedTransmit Network.schedHandle
  split <;> rfl

theorem nextState_frame {N C Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (handle : Network.Handler N C Nonce) (st : Network.State N)
    (tr : Network.Transition C Nonce)
    (h : ¬ Network.TransitionOk st tr ∨ ∃ g, tr = .global g) :
    (Network.nextState crypto addr handle st tr).nodes = st.nodes ∧
    (Network.nextState crypto addr handle st tr).sched.signed =
      st.sched.signed ∧
    (Network.nextState crypto addr handle st tr).sched.shared =
      st.sched.shared := by
  rcases h with h | ⟨g, rfl⟩
  · unfold Network.nextState
    simp only [h, not_false_eq_true, ↓reduceDIte]
    split
    · simp [Network.schedHandle]
    · exact ⟨rfl, rfl, rfl⟩
  · cases g
    unfold Network.nextState
    split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · simp_all

theorem not_ok_cases {N C Nonce : Type} (st : Network.State N)
    (tr : Network.Transition C Nonce)
    (hc : ¬ ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n) :
    ¬ Network.TransitionOk st tr ∨ ∃ g, tr = .global g := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact Or.inr ⟨g, rfl⟩
  · left
    intro hok
    obtain ⟨n, hn⟩ := honestNode_iff_guard.2 hok
    exact hc ⟨dest, ctx, l, n, rfl, hn⟩

theorem nextState_length {N C Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (handle : Network.Handler N C Nonce) (st : Network.State N)
    (tr : Network.Transition C Nonce) :
    (Network.nextState crypto addr handle st tr).nodes.length =
      st.nodes.length := by
  have := congrArg List.length
    (ProofBuilder.nextState_map_isSome crypto addr handle st tr)
  simpa using this

theorem node_present {N C Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (handle : Network.Handler N C Nonce) (st : Network.State N)
    (tr : Network.Transition C Nonce) (i : NodeID) (m : N)
    (h : HonestNode st.nodes i m) :
    ∃ m', HonestNode (Network.nextState crypto addr handle st tr).nodes i
      m' := by
  have hm := congrArg (fun l => l[i]?)
    (ProofBuilder.nextState_map_isSome crypto addr handle st tr)
  simp only [List.getElem?_map] at hm
  unfold HonestNode at h ⊢
  rw [h] at hm
  cases h' : (Network.nextState crypto addr handle st tr).nodes[i]? with
  | none => rw [h'] at hm; cases hm
  | some o =>
    cases o with
    | none => rw [h'] at hm; cases hm
    | some m' => exact ⟨m', rfl⟩

theorem nextState_honest {N C Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (handle : Network.Handler N C Nonce) (st : Network.State N)
    (tr : Network.Transition C Nonce) :
    Network.honestNodes (Network.nextState crypto addr handle st tr).nodes =
      Network.honestNodes st.nodes :=
  ProofBuilder.nextState_map_isSome crypto addr handle st tr

def Delivers {C Nonce : Type} (tr : Network.Transition C Nonce)
    (e : Network.MessageEvent) : Prop :=
  match tr with
  | .local_ dest _ (.message src msg presigs) =>
    dest = e.dest ∧ src = e.src ∧ msg = e.msg ∧
      Network.presigsMessages presigs = e.sigs
  | _ => False

theorem fair_iff {N C Nonce : Type} (e : Network.MessageEvent)
    (st : Network.State N) (tr : Network.Transition C Nonce) :
    SimpleNetwork.Fair (.messageF e) st tr ↔
      (e ∈ st.sched.pendingm → Delivers tr e) := by
  rcases tr with g | ⟨d, c, l⟩
  · rfl
  · cases l <;> rfl

theorem mem_schedHandle {C Nonce : Type} (sched : Network.Schedule)
    (tr : Network.Transition C Nonce) (e : Network.MessageEvent)
    (he : e ∈ sched.pendingm) (hd : ¬ Delivers tr e) :
    e ∈ (Network.schedHandle sched tr).pendingm := by
  unfold Network.schedHandle
  split
  · simp only [Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨he, ?_⟩
    rintro rfl
    exact hd ⟨rfl, rfl, rfl, rfl⟩
  · exact he

theorem pending_kept {N C Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (handle : Network.Handler N C Nonce) (st : Network.State N)
    (tr : Network.Transition C Nonce) (e : Network.MessageEvent)
    (he : e ∈ st.sched.pendingm) (hd : ¬ Delivers tr e) :
    e ∈ (Network.nextState crypto addr handle st tr).sched.pendingm := by
  have h := mem_schedHandle st.sched tr e he hd
  unfold Network.nextState
  split
  · split
    · exact h
    · exact he
  · split
    · split; exact he
    · simp only [Network.schedTransmit, Finset.mem_union]
      exact Or.inl h

theorem mem_pending_transmit {C Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members) (sched : Network.Schedule)
    (tr : Network.Transition C Nonce) (buf : Network.Buffer)
    (d : NodeID) (dir : Runtime.Directory.Indexed)
    (hdir : crypto.directory addr = dir.dir) (k : NodeID) (hk : k < dir.size)
    (msg : Network.Message) (sigs : List LazySignature)
    (htx : ⟨dir.address! k, msg, sigs⟩ ∈ buf) :
    ({ dest := k, src := d, msg := msg, sigs := sigs } : Network.MessageEvent) ∈
      (Network.schedTransmit crypto addr (Network.schedHandle sched tr) buf
          d).pendingm := by
  simp only [Network.schedTransmit, Finset.mem_union]
  right
  rw [Network.mem_transmitMessages]
  refine ⟨_, htx, k, ?_, rfl⟩
  exact EnumeratedNetwork.resolve_address! crypto.toCryptosystem
      addr dir hdir hk

theorem delivers_local {C Nonce : Type}
    {tr : Network.Transition C Nonce} {e : Network.MessageEvent}
    (hd : Delivers tr e) : ∃ ctx l, tr = .local_ e.dest ctx l := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact hd.elim
  rcases l with _ | ⟨src, msg, presigs⟩
  · exact hd.elim
  exact ⟨ctx, _, by rw [hd.1]⟩

theorem presigs_pair {Nonce : Type} (presigs : List (LazySignature × Nonce))
    (x y : LazySignature) (h : Network.presigsMessages presigs = [x, y]) :
    ∃ n1 n2, presigs = [(x, n1), (y, n2)] := by
  match presigs, h with
  | [(a, n1), (b, n2)], h =>
    simp [Network.presigsMessages, Dafny.Seq.gen] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨n1, n2, rfl⟩
  | [], h => simp [Network.presigsMessages, Dafny.Seq.gen] at h
  | [_], h => simp [Network.presigsMessages, Dafny.Seq.gen] at h
  | _ :: _ :: _ :: _, h => simp [Network.presigsMessages, Dafny.Seq.gen] at h

theorem presigs_none {Nonce : Type} (presigs : List (LazySignature × Nonce))
    (h : Network.presigsMessages presigs = []) : presigs = [] := by
  match presigs, h with
  | [], _ => rfl
  | _ :: _, h => simp [Network.presigsMessages, Dafny.Seq.gen] at h

theorem event_pair {C Nonce : Type} (crypto : Cryptosystem Nonce) (d : NodeID)
    (ctx : C) (src : NodeID) (msg m1 m2 : ByteArray) (n1 n2 : Nonce) :
    Network.transitionEvent crypto
      (.local_ d ctx (.message src msg [(.sig m1, n1), (.share m2, n2)])) =
      .message msg [crypto.sig (src, m1, n1), crypto.share (src, m2, n2)] := by
  simp [Network.transitionEvent, Network.signMessages, Dafny.Seq.gen]

theorem event_none {C Nonce : Type} (crypto : Cryptosystem Nonce) (d : NodeID)
    (ctx : C) (src : NodeID) (msg : ByteArray) :
    Network.transitionEvent (Nonce := Nonce) crypto
      (.local_ d ctx (.message src msg [])) = .message msg [] := by
  simp [Network.transitionEvent, Network.signMessages, Dafny.Seq.gen]

theorem filter_shrink {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, q a = true → p a = true) :
    l.filter q = l.filter p ∨ (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => left; rfl
  | cons a l ih =>
    have ih := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have hle : (l.filter q).length ≤ (l.filter p).length := by
      rcases ih with e | e
      · rw [e]
      · exact Nat.le_of_lt e
    simp only [List.filter_cons]
    cases hq : q a <;> cases hp : p a
    · simpa using ih
    · right; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exact absurd (h a List.mem_cons_self hq) (by simp [hp])
    · simp only [↓reduceIte, List.cons.injEq, true_and, List.length_cons,
        Nat.add_lt_add_iff_right]
      exact ih

end Async.ABCLemmas
