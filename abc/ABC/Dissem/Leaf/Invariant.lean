import ABC.Dissem.Leaf.Step
import Async.Netaux.NetworkLemmas

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.DissemRemoveNetwork

def leaderOf (params : List (Option DissemAPI.Parameters)) : NodeID :=
  match params.filterMap id with
  | [] => 0
  | p :: _ => p.leader

theorem leaderOf_ok (params : List (Option DissemAPI.Parameters))
    (h : _root_.ProofBuilder.Params.Agree DissemAPI.Parameters.leader params)
    (i : Nat) (p : DissemAPI.Parameters) (hp : HonestNode params i p) :
    p.leader = leaderOf params := by
  obtain ⟨s, hs⟩ := h
  rw [hs i p hp]
  have hmem : p ∈ params.filterMap id :=
    List.mem_filterMap.2 ⟨some p, List.mem_of_getElem? hp, rfl⟩
  unfold leaderOf
  cases hf : params.filterMap id with
  | nil => rw [hf] at hmem; simp at hmem
  | cons q _ =>
    have hq : q ∈ params.filterMap id := by rw [hf]; exact List.mem_cons_self
    obtain ⟨o, ho, hoq⟩ := List.mem_filterMap.1 hq
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ho
    simp only [id] at hoq
    subst hoq
    exact (hs k q hk).symm

def proposeEvent (codec : Codec.Bytes Message) (l : NodeID) (v : ByteArray)
    (i : NodeID) : Network.MessageEvent :=
  { dest := i, src := l, msg := codec.enc (.propose v),
    sigs := [.sig (codec.enc (.propose v))] }

def wakeEvent (codec : Codec.Bytes Message) (i : NodeID) :
    Network.MessageEvent :=
  { dest := i, src := i, msg := codec.enc .wake, sigs := [] }

structure Invar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node) :
    Prop where
  length : st.nodes.length = params.length
  params_eq : ∀ i n, HonestNode st.nodes i n →
    n.params.leader = leaderOf params ∧
      n.params.dir.dir = crypto.directory addr ∧
      n.params.size = params.length ∧ n.params.id = i
  signed : ∀ i m n, Envelope.mk i m ∈ st.sched.signed →
    HonestNode st.nodes i n →
    ∃ v, n.proposed = some v ∧ m = codec.enc (.propose v)
  proposed : ∀ i n v, HonestNode st.nodes i n → n.proposed = some v →
    i = leaderOf params ∧
      Envelope.mk i (codec.enc (.propose v)) ∈ st.sched.signed
  recorded : ∀ i n v l nl, HonestNode st.nodes i n → n.recorded = some v →
    HonestNode st.nodes l nl → l = leaderOf params → nl.proposed = some v
  notified : ∀ i n, HonestNode st.nodes i n → n.notified = true →
    n.recorded.isSome = true
  pendPropose : ∀ l nl v i ni, HonestNode st.nodes l nl →
    nl.proposed = some v → HonestNode st.nodes i ni → ni.recorded = none →
    proposeEvent codec l v i ∈ st.sched.pendingm
  pendWake : ∀ i ni, HonestNode st.nodes i ni → ni.recorded.isSome = true →
    ni.notified = false → wakeEvent codec i ∈ st.sched.pendingm

theorem hon_true {nodes : List (Option Node)} {j : Nat} :
    (Network.honestNodes nodes)[j]? = some true ↔
      ∃ n, HonestNode nodes j n := by
  unfold Network.honestNodes HonestNode
  simp only [List.getElem?_map]
  cases h : nodes[j]? with
  | none => simp
  | some o => cases o <;> simp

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

theorem verify_of_mem {Nonce : Type} (crypto : Cryptosystem Nonce)
    (hon : List Bool) (signed : Finset Envelope) (j : Nat) (m : ByteArray)
    (nc : Nonce) (h : Envelope.mk j m ∈ signed) :
    Network.verify crypto hon signed j m (crypto.sig (j, m, nc)) () = true := by
  unfold Network.verify EnumeratedNetwork.verify
  simp only [decide_eq_true_eq]
  exact ⟨⟨nc, rfl⟩, fun _ => h⟩

noncomputable abbrev nverify {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : Network.State Node) : Async.NodeRuntime.Verifier :=
  EnumeratedNetwork.nodeVerify crypto.toCryptosystem
    (Network.honestNodes st.nodes) st.sched.signed

theorem nverify_honest {Nonce : Type} (crypto : Cryptosystem Nonce)
    {st : Network.State Node} {j : Nat} {nj : Node}
    (hj : HonestNode st.nodes j nj) {m s : ByteArray}
    (h : nverify crypto st j m s () = true) :
    Envelope.mk j m ∈ st.sched.signed :=
  verify_honest crypto st.sched.signed hj
    ((EnumeratedNetwork.nodeVerify_eq_true_iff _ _ _ _ _ _).1 h).2

theorem nverify_of_mem {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : Network.State Node) (j : Nat) (m : ByteArray) (nc : Nonce)
    (hj : j < st.nodes.length) (h : Envelope.mk j m ∈ st.sched.signed) :
    nverify crypto st j m (crypto.sig (j, m, nc)) () = true :=
  (EnumeratedNetwork.nodeVerify_eq_true_iff _ _ _ _ _ _).2
    ⟨by simpa [Network.honestNodes] using hj,
      verify_of_mem crypto _ _ _ _ _ h⟩

section

variable {Nonce : Type} (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes Message) (st : Network.State Node)

noncomputable abbrev inpAt (ctx : DissemAPI.Context) (evt : Event) : AInput :=
  ABCLemmas.inp crypto st ctx evt

noncomputable abbrev after (dest : NodeID) (ctx : DissemAPI.Context)
    (l : Network.LocalTransition Nonce) (n : Node) : Node :=
  stepNode codec n (inpAt crypto st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l)))

noncomputable abbrev afterBuf (dest : NodeID) (ctx : DissemAPI.Context)
    (l : Network.LocalTransition Nonce) (n : Node) : Network.Buffer :=
  stepBuf codec n (inpAt crypto st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l)))

theorem nextState_eq (addr : Network.Addresses crypto.members) (dest : NodeID)
    (ctx : DissemAPI.Context) (l : Network.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes dest n) :
    Network.nextState crypto addr (handler codec) st (.local_ dest ctx l) =
      { sched := Network.schedTransmit crypto addr
          (Network.schedHandle st.sched (.local_ dest ctx l))
          (afterBuf crypto codec st dest ctx l n) dest,
        nodes := st.nodes.set dest (some (after crypto codec st dest ctx l n))
      } := by
  rw [ABCLemmas.nextState_ok crypto addr (handler codec) st dest ctx l n hn,
    handler_eq codec n _ rfl rfl]
  simp only [ABCLemmas.inp, Finset.empty_union]
  rfl

end

theorem nsys_inp {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} {codec : Codec.Bytes Message}
    {params : List (Option DissemAPI.Parameters)} {st : Network.State Node}
    (hI : Invar crypto addr codec params st) {dest : NodeID} {n : Node}
    (hn : HonestNode st.nodes dest n) (ctx : DissemAPI.Context) (evt : Event) :
    nsys n (ABCLemmas.inp crypto st ctx evt) =
      Network.nodeProcedures crypto n.params.dir
        (Network.honestNodes st.nodes) st.sched.signed st.sched.shared := by
  obtain ⟨-, hd, hz, -⟩ := hI.params_eq dest n hn
  exact Network.procedures_atNodes crypto _ _ _ _ hd.symm (by
    show n.params.size = _
    rw [hz, ← hI.length]; simp [Network.honestNodes])

theorem nsys_verify {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} {codec : Codec.Bytes Message}
    {params : List (Option DissemAPI.Parameters)} {st : Network.State Node}
    (hI : Invar crypto addr codec params st) {dest : NodeID} {n : Node}
    (hn : HonestNode st.nodes dest n) (ctx : DissemAPI.Context) (evt : Event) :
    (nsys n (ABCLemmas.inp crypto st ctx evt)).verify = nverify crypto st := by
  rw [nsys_inp hI hn]; rfl

theorem stepNode_params (codec : Codec.Bytes Message) (n : Node) (i : AInput) :
    (stepNode codec n i).params = n.params := by
  unfold stepNode; split <;> simp [propNode_params, msgNode_params]

theorem stepNode_proposed (codec : Codec.Bytes Message) (n : Node)
    (i : AInput) : (stepNode codec n i).proposed =
      (propNode n i.ctx).proposed := by
  unfold stepNode; split <;> simp [msgNode_proposed]

theorem stepNode_recorded_some (codec : Codec.Bytes Message) (n : Node)
    (i : AInput) (w : ByteArray) (h : n.recorded = some w) :
    (stepNode codec n i).recorded = some w := by
  unfold stepNode
  split
  · rw [propNode_recorded, h]
  · rw [msgNode_recorded]
    split
    · rename_i v hv
      have := (recordNow_some _ _ _ _ _ _ hv).1
      rw [propNode_recorded, h] at this; cases this
    · rw [propNode_recorded, h]

theorem stepNode_recorded_cases (codec : Codec.Bytes Message) (n : Node)
    (i : AInput) (w : ByteArray) (h : (stepNode codec n i).recorded = some w) :
    n.recorded = some w ∨ ∃ emsg esigs, i.evt = .message emsg esigs ∧
      recordNow codec (nsys n i).verify (propNode n i.ctx) emsg esigs =
        some w := by
  unfold stepNode at h
  split at h
  · rw [propNode_recorded] at h; exact Or.inl h
  · rename_i emsg esigs hevt
    rw [msgNode_recorded] at h
    split at h
    · cases h; exact Or.inr ⟨emsg, esigs, hevt, by assumption⟩
    · rw [propNode_recorded] at h; exact Or.inl h

theorem stepNode_notified (codec : Codec.Bytes Message) (n : Node)
    (i : AInput) : (stepNode codec n i).notified =
      match i.evt with
      | .interrupt => n.notified
      | .message _ _ => (n.notified || n.recorded.isSome) := by
  unfold stepNode
  cases h : i.evt <;>
    simp [propNode_notified, msgNode_notified, propNode_recorded]

theorem stepNode_recorded_interrupt (codec : Codec.Bytes Message) (n : Node)
    (i : AInput) (h : i.evt = .interrupt) :
    (stepNode codec n i).recorded = n.recorded := by
  unfold stepNode; rw [h]; exact propNode_recorded n i.ctx

theorem presigs_one {Nonce : Type} (presigs : List (LazySignature × Nonce))
    (x : LazySignature) (h : Network.presigsMessages presigs = [x]) :
    ∃ n1, presigs = [(x, n1)] := by
  match presigs, h with
  | [(a, n1)], h =>
    simp [Network.presigsMessages, Dafny.Seq.gen] at h
    obtain rfl := h
    exact ⟨n1, rfl⟩
  | [], h => simp [Network.presigsMessages, Dafny.Seq.gen] at h
  | _ :: _ :: _, h => simp [Network.presigsMessages, Dafny.Seq.gen] at h

theorem event_one {C Nonce : Type} (crypto : Cryptosystem Nonce) (d : NodeID)
    (ctx : C) (src : NodeID) (msg m1 : ByteArray) (n1 : Nonce) :
    Network.transitionEvent crypto
      (.local_ d ctx (.message src msg [(.sig m1, n1)])) =
      .message msg [crypto.sig (src, m1, n1)] := by
  simp [Network.transitionEvent, Network.signMessages, Dafny.Seq.gen]

theorem deliver_propose {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    {params : List (Option DissemAPI.Parameters)}
    (st : Network.State Node) (hI : Invar crypto addr codec params st)
    {dest : NodeID} (ctx : DissemAPI.Context) (n : Node)
    (hn : HonestNode st.nodes dest n)
    (v : ByteArray) (nc : Nonce) (hr : n.recorded = none)
    (hl : n.params.leader < n.params.size)
    (hsg : Envelope.mk n.params.leader (codec.enc (.propose v)) ∈
      st.sched.signed) :
    (stepNode codec n (inpAt crypto st ctx (.message (codec.enc (.propose v))
      [crypto.sig (n.params.leader, codec.enc (.propose v), nc)]))).recorded =
      some v := by
  have he : (inpAt crypto st ctx (.message (codec.enc (.propose v))
      [crypto.sig (n.params.leader, codec.enc (.propose v), nc)])).evt =
      .message (codec.enc (.propose v))
        [crypto.sig (n.params.leader, codec.enc (.propose v), nc)] := rfl
  unfold stepNode
  simp only [he, msgNode_recorded]
  rw [nsys_verify hI hn]
  rw [recordNow_of codec _ _ _ _ v (by rw [propNode_recorded, hr])
    (ABCLemmas.dec_enc hinv _)]
  simp only [DissemImplementation.proposalValid, propNode_params,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hl, nverify_of_mem crypto st _ _ _ ?_ hsg⟩
  rw [hI.length, ← (hI.params_eq dest n hn).2.2.1]; exact hl

theorem invar_local {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st) (dest : NodeID)
    (ctx : DissemAPI.Context) (l : Network.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes dest n) : Invar crypto addr codec params
      (Network.nextState crypto addr (handler codec) st
        (.local_ dest ctx l)) := by
  have hd := hn.lt
  have hpar := hI.params_eq dest n hn
  have hsize : n.params.size = params.length := hpar.2.2.1
  have hid : n.params.id = dest := hpar.2.2.2
  have hlead : n.params.leader = leaderOf params := hpar.1
  have hdir : crypto.directory addr = n.params.dir.dir := hpar.2.1.symm
  have hkept := ABCLemmas.pending_kept crypto addr (handler codec) st
    (.local_ dest ctx l)
  have hnv := nsys_verify hI hn ctx
  have heq := nextState_eq crypto codec st addr dest ctx l n hn
  generalize hevt : Network.transitionEvent crypto (.local_ dest ctx l) = evt
    at heq
  have hevt' := hevt
  simp only [after, afterBuf] at heq
  rw [hevt] at heq
  generalize hst' : Network.nextState crypto addr (handler codec) st
    (.local_ dest ctx l) = st' at hkept heq
  generalize hn' : stepNode codec n (inpAt crypto st ctx evt) = n' at heq
  generalize hB : stepBuf codec n (inpAt crypto st ctx evt) = B at heq
  have hnodes : st'.nodes = st.nodes.set dest (some n') := by rw [heq]
  have hsig :
      st'.sched.signed = st.sched.signed ∪ Network.sealMessages B dest :=
    by rw [heq, ABCLemmas.sched_signed]
  have hnew : ∀ k < n.params.size, ∀ msg sigs,
      (⟨n.params.dir.address! k, msg, sigs⟩ : Network.Transmission) ∈ B →
      Network.MessageEvent.mk k dest msg sigs ∈ st'.sched.pendingm := by
    intro k hk msg sigs htx
    rw [heq]
    exact ABCLemmas.mem_pending_transmit crypto addr _ _ B dest n.params.dir
      hdir k hk msg sigs htx
  have back : ∀ i m, HonestNode st'.nodes i m →
      (i = dest ∧ m = n') ∨ (i ≠ dest ∧ HonestNode st.nodes i m) := by
    intro i m; rw [hnodes]; exact (ABCLemmas.honestNode_set hd).1
  have fwd : ∀ i m, HonestNode st.nodes i m → i ≠ dest →
      HonestNode st'.nodes i m := by
    intro i m h hne; rw [hnodes]
    exact (ABCLemmas.honestNode_set hd).2 (Or.inr ⟨hne, h⟩)
  have hn'h : HonestNode st'.nodes dest n' := by
    rw [hnodes]; exact (ABCLemmas.honestNode_set hd).2 (Or.inl ⟨rfl, rfl⟩)
  have hlen : st'.nodes.length = st.nodes.length := by
    rw [hnodes, List.length_set]
  have hsigsub : st.sched.signed ⊆ st'.sched.signed := by
    rw [hsig]; exact Finset.subset_union_left
  have hpar' : n'.params = n.params := by rw [← hn', stepNode_params]
  have hprop_mono : ∀ w, n.proposed = some w → n'.proposed = some w := by
    intro w h; rw [← hn', stepNode_proposed]
    exact propNode_proposed_some n _ w h
  have hprop_cases : ∀ w, n'.proposed = some w →
      n.proposed = some w ∨ proposeNow n ctx = some w := by
    intro w h; rw [← hn', stepNode_proposed] at h
    exact propNode_proposed_cases n _ w h
  have hrec_mono : ∀ w, n.recorded = some w → n'.recorded = some w := by
    intro w h; rw [← hn']; exact stepNode_recorded_some codec n _ w h
  have hrec_cases : ∀ w, n'.recorded = some w → n.recorded = some w ∨
      ∃ emsg esigs, evt = .message emsg esigs ∧
        recordNow codec (nverify crypto st) (propNode n ctx) emsg esigs =
          some w := by
    intro w h; rw [← hn'] at h
    have := stepNode_recorded_cases codec n _ w h
    rwa [hnv] at this
  have hnot_int : evt = .interrupt → n'.notified = n.notified := by
    intro h; rw [← hn', stepNode_notified]; simp [inpAt, ABCLemmas.inp, h]
  have hnot_msg : ∀ emsg esigs, evt = .message emsg esigs →
      n'.notified = (n.notified || n.recorded.isSome) := by
    intro emsg esigs h; rw [← hn', stepNode_notified]
    simp [inpAt, ABCLemmas.inp, h]
  have hdl_dest : ∀ e, ABCLemmas.Delivers (.local_ dest ctx l) e →
      e.dest = dest :=
    fun e h => by
      rcases l with _ | ⟨src, msg, presigs⟩
      · exact h.elim
      · exact h.1.symm
  have hrec_new : ∀ w emsg esigs, recordNow codec (nverify crypto st)
      (propNode n ctx) emsg esigs = some w →
      ∀ ll nl, HonestNode st.nodes ll nl → ll = leaderOf params →
        nl.proposed = some w := by
    intro w emsg esigs hr ll nl hl hll
    obtain ⟨-, -, hv⟩ := recordNow_some _ _ _ _ _ _ hr
    rw [propNode_params, hlead] at hv
    unfold DissemImplementation.proposalValid at hv
    split at hv
    · simp only [Bool.and_eq_true] at hv
      subst hll
      have he := nverify_honest crypto hl hv.2
      obtain ⟨v', hv', henc⟩ := hI.signed _ _ _ he hl
      have hw := ABCLemmas.enc_injective hinv henc
      simp only [DissemMessage.Message.propose.injEq] at hw
      rw [hw]; exact hv'
    · cases hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; exact hI.length
  · intro i m hm
    rcases back i m hm with ⟨rfl, rfl⟩ | ⟨-, hm⟩
    · rw [hpar']; exact hpar
    · exact hI.params_eq i m hm
  ·
    intro i msg m he hm
    rw [hsig, Finset.mem_union] at he
    rcases back i m hm with ⟨rfl, rfl⟩ | ⟨hne, hm⟩
    · rcases he with he | he
      · obtain ⟨v, hv, rfl⟩ := hI.signed _ _ _ he hn
        exact ⟨v, hprop_mono v hv, rfl⟩
      · rw [Network.mem_sealMessages] at he
        obtain ⟨-, tx, htx, hs⟩ := he
        rw [← hB] at htx
        rcases mem_stepBuf codec n _ tx htx with ⟨v, d, hv, -, rfl⟩ |
            ⟨-, -, -, -, -, -, rfl⟩
        · simp only [propTx, List.mem_cons, Network.LazySignature.sig.injEq,
            List.not_mem_nil, or_false] at hs
          refine ⟨v, ?_, hs⟩
          rw [← hn', stepNode_proposed, propNode_proposed]
          simp only [inpAt, ABCLemmas.inp] at hv ⊢
          rw [hv]
        · simp [wakeTx] at hs
    · rcases he with he | he
      · exact hI.signed _ _ _ he hm
      · exact absurd ((Network.mem_sealMessages _ _ _).1 he).1 hne
  ·
    intro i m v hm hv
    rcases back i m hm with ⟨rfl, rfl⟩ | ⟨-, hm⟩
    · rcases hprop_cases v hv with h | h
      · obtain ⟨h1, h2⟩ := hI.proposed _ _ _ hn h
        exact ⟨h1, hsigsub h2⟩
      · obtain ⟨-, -, hl⟩ := proposeNow_some n ctx v h
        refine ⟨by rw [← hid, hl, hlead], ?_⟩
        have htx := propTx_mem codec n (inpAt crypto st ctx evt) v h i
          (by rw [hsize, ← hI.length]; exact hd)
        rw [hB] at htx
        rw [hsig, Finset.mem_union, Network.mem_sealMessages]
        exact Or.inr ⟨rfl, _, htx, by simp [propTx]⟩
    · obtain ⟨h1, h2⟩ := hI.proposed _ _ _ hm hv
      exact ⟨h1, hsigsub h2⟩
  ·
    intro i m v ll ml hm hv hl hll
    have hlold : ∀ nl, HonestNode st.nodes ll nl → nl.proposed = some v →
        ml.proposed = some v := by
      intro nl hnl hp
      rcases back ll ml hl with ⟨rfl, rfl⟩ | ⟨-, hl'⟩
      · rw [hnl.unique hn] at hp; exact hprop_mono v hp
      · rw [hl'.unique hnl]; exact hp
    obtain ⟨nl, hnl, -⟩ : ∃ nl, HonestNode st.nodes ll nl ∧ True := by
      rcases back ll ml hl with ⟨rfl, rfl⟩ | ⟨-, hl'⟩
      · exact ⟨n, hn, trivial⟩
      · exact ⟨ml, hl', trivial⟩
    refine hlold nl hnl ?_
    rcases back i m hm with ⟨rfl, rfl⟩ | ⟨-, hm⟩
    · rcases hrec_cases v hv with h | ⟨emsg, esigs, -, h⟩
      · exact hI.recorded _ _ _ _ _ hn h hnl hll
      · exact hrec_new v emsg esigs h ll nl hnl hll
    · exact hI.recorded _ _ _ _ _ hm hv hnl hll
  ·
    intro i m hm hnt
    rcases back i m hm with ⟨rfl, rfl⟩ | ⟨-, hm⟩
    · cases he : evt with
      | interrupt =>
        rw [hnot_int he] at hnt
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hI.notified _ _ hn hnt)
        rw [hrec_mono w hw]; rfl
      | message emsg esigs =>
        rw [hnot_msg emsg esigs he] at hnt
        simp only [Bool.or_eq_true] at hnt
        have hs : n.recorded.isSome = true := by
          rcases hnt with h | h
          · exact hI.notified _ _ hn h
          · exact h
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
        rw [hrec_mono w hw]; rfl
    · exact hI.notified _ _ hm hnt
  ·
    intro ll nl v i ni hl hv hi hr
    have hr0 : ∀ ni0, HonestNode st.nodes i ni0 → ni0.recorded = none := by
      intro ni0 hi0
      rcases back i ni hi with ⟨rfl, rfl⟩ | ⟨-, hi'⟩
      · rw [hi0.unique hn]
        cases h : n.recorded with
        | none => rfl
        | some w => rw [hrec_mono w h] at hr; cases hr
      · rw [hi0.unique hi']; exact hr
    obtain ⟨ni0, hi0⟩ : ∃ ni0, HonestNode st.nodes i ni0 := by
      rcases back i ni hi with ⟨rfl, rfl⟩ | ⟨-, hi'⟩
      · exact ⟨n, hn⟩
      · exact ⟨ni, hi'⟩
    have hold : (∃ nl0, HonestNode st.nodes ll nl0 ∧ nl0.proposed = some v) ∨
        (ll = dest ∧ proposeNow n ctx = some v) := by
      rcases back ll nl hl with ⟨rfl, rfl⟩ | ⟨-, hl'⟩
      · rcases hprop_cases v hv with h | h
        · exact Or.inl ⟨n, hn, h⟩
        · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨nl, hl', hv⟩
    rcases hold with ⟨nl0, hl0, hv0⟩ | ⟨rfl, hpn⟩
    · have hpend := hI.pendPropose _ _ _ _ _ hl0 hv0 hi0 (hr0 ni0 hi0)
      refine hkept _ hpend fun hdl => ?_
      have hdi : i = dest := hdl_dest _ hdl
      subst hdi
      have hll := (hI.proposed _ _ _ hl0 hv0)
      rcases l with _ | ⟨src, msg, presigs⟩
      · exact hdl.elim
      obtain ⟨-, hsrc, hmsg, hsigs⟩ := hdl
      simp only [proposeEvent] at hsrc hmsg hsigs
      obtain ⟨nc, rfl⟩ := presigs_one presigs _ hsigs
      subst hsrc hmsg
      rw [event_one] at hevt
      have hrec := deliver_propose crypto hinv st hI ctx n hn v nc (hr0 n hn)
        (by rw [hlead, hsize, ← hI.length, ← hll.1]; exact hl0.lt)
        (by rw [hlead, ← hll.1]; exact hll.2)
      rw [hlead, ← hll.1, hevt, hn'] at hrec
      rcases back i ni hi with ⟨-, rfl⟩ | ⟨hne, -⟩
      · rw [hrec] at hr; cases hr
      · exact hne rfl
    ·
      have htx := propTx_mem codec n (inpAt crypto st ctx evt) v hpn i
        (by rw [hsize, ← hI.length]; exact hi0.lt)
      rw [hB] at htx
      simpa [propTx, proposeEvent] using
        hnew i (by rw [hsize, ← hI.length]; exact hi0.lt) _ _ htx
  ·
    intro i ni hi hs hnf
    rcases back i ni hi with ⟨rfl, rfl⟩ | ⟨hne, hi'⟩
    · cases hr0 : n.recorded with
      | some w =>
        cases he : evt with
        | interrupt =>
          rw [hnot_int he] at hnf
          refine hkept _ (hI.pendWake _ _ hn (by rw [hr0]; rfl) hnf)
            fun hdl => ?_
          rcases l with _ | ⟨src, msg, presigs⟩
          · exact hdl.elim
          · rw [he] at hevt; simp [Network.transitionEvent] at hevt
        | message emsg esigs =>
          rw [hnot_msg emsg esigs he] at hnf
          simp [hr0] at hnf
      | none =>
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
        rcases hrec_cases w hw with h | ⟨emsg, esigs, he, h⟩
        · rw [hr0] at h; cases h
        · have hlt : n.params.id < n.params.size := by
            rw [hid, hsize, ← hI.length]; exact hd
          have htx := wakeTx_mem codec n (inpAt crypto st ctx evt) emsg esigs w
            he (by rw [hnv]; exact h) hlt
          rw [hB] at htx
          simpa [wakeTx, wakeEvent, hid] using hnew _ hlt _ _ htx
    · refine hkept _ (hI.pendWake _ _ hi' hs hnf) fun hdl => ?_
      exact hne (hdl_dest _ hdl)

theorem invar_congr {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} {codec : Codec.Bytes Message}
    {params : List (Option DissemAPI.Parameters)}
    {st st' : Network.State Node} (hn : st'.nodes = st.nodes)
    (hs : st'.sched.signed = st.sched.signed)
    (hp : ∀ e ∈ st.sched.pendingm, (∃ m, HonestNode st.nodes e.dest m) →
      e ∈ st'.sched.pendingm) (hI : Invar crypto addr codec params st) :
    Invar crypto addr codec params st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  rw [← hn] at hp
  rw [← hn, ← hs] at *
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · intro ll nl v i ni hl hv hi hr
    exact hp _ (h7 ll nl v i ni hl hv hi hr) ⟨ni, hi⟩
  · intro i ni hi hs hnf
    exact hp _ (h8 i ni hi hs hnf) ⟨ni, hi⟩

theorem invar_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (tr : Network.Transition DissemAPI.Context Nonce)
    (hI : Invar crypto addr codec params st) : Invar crypto addr codec params
      (Network.nextState crypto addr (handler codec) st tr) := by
  by_cases hc : ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n
  · obtain ⟨dest, ctx, l, n, rfl, hn⟩ := hc
    exact invar_local crypto hinv params st hI dest ctx l n hn
  · obtain ⟨h1, h2, -⟩ := ABCLemmas.nextState_frame crypto addr (handler codec)
      st tr (ABCLemmas.not_ok_cases st tr hc)
    refine invar_congr h1 h2 ?_ hI
    rintro e he ⟨m, hm⟩
    refine ABCLemmas.pending_kept crypto addr (handler codec) st tr e he
      fun hdl => ?_
    obtain ⟨ctx, l, rfl⟩ := ABCLemmas.delivers_local hdl
    exact hc ⟨_, ctx, l, m, rfl, hm⟩

theorem initNodes_eq (params : List (Option DissemAPI.Parameters)) :
    Network.initNodes DissemImplementation.init params =
      params.map (Option.map DissemImplementation.init) := by
  apply List.ext_getElem
  · simp [Network.initNodes]
  · intro i h1 h2
    simp only [Network.initNodes, Dafny.Seq.getElem_gen, List.getElem_map,
      Fin.getElem_fin]
    split <;> simp_all

theorem init_honest (params : List (Option DissemAPI.Parameters))
    (st : Network.State Node)
    (hinit : Network.Init DissemImplementation.init params st) (i : NodeID)
    (n : Node) (hn : HonestNode st.nodes i n) :
    ∃ p, HonestNode params i p ∧ n = DissemImplementation.init p := by
  obtain ⟨-, hnodes⟩ := hinit
  rw [initNodes_eq] at hnodes
  rw [hnodes, honestNode_map] at hn
  obtain ⟨p, hp, rfl⟩ := hn
  exact ⟨p, hp, rfl⟩

theorem invar_init {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters))
    (hP : DissemAPI.implParamsOkAt (crypto.directory addr) params)
    (hA : _root_.ProofBuilder.Params.Agree DissemAPI.Parameters.leader params)
    (st : Network.State Node)
    (hinit : Network.Init DissemImplementation.init params st) :
    Invar crypto addr codec params st := by
  have hhon := init_honest params st hinit
  obtain ⟨⟨hsg, -, -⟩, hnodes⟩ := hinit
  rw [initNodes_eq] at hnodes
  have hsg' : st.sched.signed = ∅ := Finset.card_eq_zero.1 hsg
  have hinit' : ∀ i n, HonestNode st.nodes i n →
      n.proposed = none ∧ n.recorded = none ∧ n.notified = false := by
    intro i n hn
    obtain ⟨p, -, rfl⟩ := hhon i n hn
    simp [DissemImplementation.init]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnodes, List.length_map]
  · intro i n hn
    obtain ⟨p, hp, rfl⟩ := hhon i n hn
    obtain ⟨hs, hid⟩ := hP.1 i p hp
    exact ⟨leaderOf_ok params hA i p hp, hP.2 i p hp, hs, hid⟩
  · intro i m n he; rw [hsg'] at he; simp at he
  · intro i n v hn hv
    rw [(hinit' i n hn).1] at hv; cases hv
  · intro i n v l nl hn hv
    rw [(hinit' i n hn).2.1] at hv; cases hv
  · intro i n hn hv
    rw [(hinit' i n hn).2.2] at hv; cases hv
  · intro l nl v i ni hl hv
    rw [(hinit' l nl hl).1] at hv; cases hv
  · intro i ni hi hs
    rw [(hinit' i ni hi).2.1] at hs; cases hs

end Async.DissemRemoveNetwork
