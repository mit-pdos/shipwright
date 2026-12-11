import PB.Lemmas
import PB.Implementation
import PB.Properties
import Async.Link.Spec
import Async.Link.Reduction
import Async.Link.AbstractProof
import Async.Pbftaux.Spec.LibraryFacts
import Framework.HonestNodeProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.PBRemoveNetwork

section MapLemmas

private theorem contains_insert_self (m : Dafny.Map NodeID ByteArray)
    (k : NodeID) (v : ByteArray) : (m.insert k v).contains k = true := by
  simp [Dafny.Map.contains]

private theorem contains_insert_of_ne (m : Dafny.Map NodeID ByteArray)
    (k k' : NodeID) (v : ByteArray) (h : k' ≠ k) :
    (m.insert k v).contains k' = m.contains k' := by
  simp [Dafny.Map.contains, Dafny.Map.get?_insert_of_ne _ _ _ _ h]

private theorem size_insert_of_contains_false (m : Dafny.Map NodeID ByteArray)
    (k : NodeID) (v : ByteArray) (h : m.contains k = false) :
    (m.insert k v).size = m.size + 1 :=
  Dafny.Map.size_insert_of_not_mem _ _ _ (by
    rw [Dafny.Map.mem_iff_contains]; simp [h])

private theorem size_empty : (∅ : Dafny.Map NodeID ByteArray).size = 0 := rfl

end MapLemmas

abbrev Node := PBImplementation.Node

abbrev Message := PBImplementation.Message

abbrev rd := AbstractPB.contextReader

abbrev AInput := Async.Runtime.Input Network.Buffer PBAPI.Context LazySignature

def handler (codec : Codec.Bytes Message) :
    Async.Runtime.Handler Node Network.Buffer PBAPI.Context LazySignature :=
  PBImplementation.handle codec

theorem handler_eq (codec : Codec.Bytes Message) :
    (ProofBuilder.networkProgram PBImplementation.leaf).handle codec =
      handler codec :=
  rfl

abbrev nsys (n : Node) (i : AInput) :
    Async.NodeRuntime.Procedures Network.Buffer LazySignature :=
  i.sys.atNodes n.params.dir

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

def proposeTx (codec : Codec.Bytes Message) (dir : Runtime.Directory.Indexed)
    (v p : ByteArray) (d : NodeID) : Network.Transmission :=
  { dest := dir.address! d, msg := codec.enc (.propose v p),
    sigs := [.sig (codec.enc (.propose v p))] }

def echoTx (codec : Codec.Bytes Message) (n : Node) (v p : ByteArray) :
    Network.Transmission :=
  { dest := n.params.dir.address! n.params.sender,
    msg := codec.enc (.echo n.params.id),
    sigs := [.share (codec.enc (.propose v p))] }

def echoBuf (codec : Codec.Bytes Message) (n : Node) (v p : ByteArray) :
    Network.Buffer :=
  sendTo n.params.dir n.params.sender (codec.enc (.echo n.params.id))
    [.share (codec.enc (.propose v p))]

def wakeTx (codec : Codec.Bytes Message) (n : Node) : Network.Transmission :=
  { dest := n.params.dir.address! n.params.sender,
    msg := codec.enc (.echo n.params.id), sigs := [] }

def wakeBuf (codec : Codec.Bytes Message) (n : Node) : Network.Buffer :=
  sendTo n.params.dir n.params.sender (codec.enc (.echo n.params.id)) []

theorem mem_echoBuf {codec : Codec.Bytes Message} {n : Node} {v p : ByteArray}
    {tx : Network.Transmission} :
    tx ∈ echoBuf codec n v p ↔ n.params.sender < n.params.size ∧
      tx = echoTx codec n v p :=
  mem_sendTo

theorem mem_wakeBuf {codec : Codec.Bytes Message} {n : Node}
    {tx : Network.Transmission} :
    tx ∈ wakeBuf codec n ↔ n.params.sender < n.params.size ∧
      tx = wakeTx codec n :=
  mem_sendTo

inductive Step (codec : Codec.Bytes Message) (n : Node) (i : AInput) :
    Node → Network.Buffer → Prop where
  | idle (n' : Node) (hparams : n'.params = n.params)
      (hprop : n'.proposed = n.proposed) (hecho : n'.echoed = n.echoed)
      (hcert : n'.cert = n.cert) (hnot : n'.notified = n.notified)
      (hnoprop : i.evt = .interrupt →
        ¬ (n.params.id = n.params.sender ∧ n.proposed = none ∧
          (i.ctx.propose ()).isSome = true)) :
      Step codec n i n' i.env
  | propose (v p : ByteArray) (hevt : i.evt = .interrupt)
      (hid : n.params.id = n.params.sender) (hprop : n.proposed = none)
      (hctx : i.ctx.propose () = some (v, p)) :
      Step codec n i { n with proposed := some (v, p) }
        (i.env ∪ (Finset.range n.params.size).image
          (proposeTx codec n.params.dir v p))
  | echo (emsg s v p : ByteArray) (hevt : i.evt = .message emsg [s])
      (hdec : codec.dec emsg = some (.propose v p))
      (hecho : n.echoed = none)
      (hver : (nsys n i).verify n.params.sender emsg s () = true)
      (hev : i.ctx.ev v p = true) :
      Step codec n i { n with echoed := some (v, p) }
        (i.env ∪ echoBuf codec n v p)
  | certify (s : ByteArray) (j : NodeID) (v p ts : ByteArray)
      (hid : n.params.id = n.params.sender)
      (hprop : n.proposed = some (v, p)) (hcert : n.cert = none)
      (hcomb : (nsys n i).threshold.combine (codec.enc (.propose v p))
        (n.shares.insert j s) = some ts) :
      Step codec n i
        { n with shares := n.shares.insert j s, cert := some (v, p, ts) }
        (i.env ∪ wakeBuf codec n)
  | notify (emsg : ByteArray) (esigs : List ByteArray)
      (hevt : i.evt = .message emsg esigs) (hcert : n.cert.isSome = true) :
      Step codec n i { n with notified := true } i.env

theorem handler_step (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (hsign : i.sys.sign = Network.sign)
    (hshare : i.sys.threshold.signShare = Network.signShare)
    (htr : i.sys.transmit = Network.transmit) :
    Step codec n i (handler codec n i).1 (handler codec n i).2 := by
  obtain ⟨sys, env, ctx, evt⟩ := i
  simp only at hsign hshare htr
  cases evt with
  | interrupt =>
    simp only [handler, PBImplementation.handle, Async.Runtime.Input.atNodes,
      PBImplementation.handleHelper, PBImplementation.handleInterrupt]
    split_ifs with hc
    · split
      · rename_i v p hctx
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none]
          at hc
        simp only [Async.Runtime.Procedures.atNodes_transmit,
          Async.Runtime.Procedures.atNodes_sign, htr, hsign]
        rw [LibraryFacts.transmitAll_node _ _ _ _ _ (Nat.le_refl _)]
        exact Step.propose v p rfl hc.1 hc.2 hctx
      · rename_i hctx
        refine Step.idle _ rfl rfl rfl rfl rfl (fun _ h => ?_)
        simp only [hctx, Option.isSome_none, Bool.false_eq_true, and_false] at h
    · refine Step.idle _ rfl rfl rfl rfl rfl (fun _ h => ?_)
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
        not_and] at hc
      exact hc h.1 h.2.1
  | message emsg esigs =>
    simp only [handler, PBImplementation.handle, Async.Runtime.Input.atNodes,
      PBImplementation.handleHelper, PBImplementation.handleMessage]
    split_ifs with hcs
    · exact Step.notify emsg esigs rfl hcs
    split
    · rename_i v p hdec
      simp only [PBImplementation.handlePropose]
      split_ifs with hc hc'
      · simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none]
          at hc hc'
        obtain ⟨he, hl⟩ := hc
        obtain ⟨hver, hev⟩ := hc'
        obtain ⟨s, rfl⟩ : ∃ s, esigs = [s] := by
          match esigs, hl with
          | [s], _ => exact ⟨s, rfl⟩
        simp only [List.getElem!_cons_zero] at hver ⊢
        simp only [Async.Runtime.Procedures.atNodes_transmit,
          Async.Runtime.Procedures.atNodes_threshold,
          Async.Runtime.Threshold.atNodes_signShare, htr, hshare,
          transmitter_sendTo]
        exact Step.echo emsg s v p rfl hdec he hver hev
      · exact Step.idle _ rfl rfl rfl rfl rfl nofun
      · exact Step.idle _ rfl rfl rfl rfl rfl nofun
    · rename_i j hdec
      simp only [PBImplementation.handleEcho]
      split
      · rename_i v p hp
        split_ifs with hc hv hq
        · split
          · rename_i ts hcomb
            simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
              decide_eq_true_eq] at hc
            obtain ⟨⟨⟨⟨hid, hcn⟩, hl⟩, -⟩, -⟩ := hc
            obtain ⟨s, rfl⟩ : ∃ s, esigs = [s] := by
              match esigs, hl with
              | [s], _ => exact ⟨s, rfl⟩
            simp only [List.getElem!_cons_zero] at hcomb ⊢
            simp only [Async.Runtime.Procedures.atNodes_transmit, htr,
              transmitter_sendTo]
            exact Step.certify s j v p ts hid hp hcn hcomb
          · exact Step.idle _ rfl rfl rfl rfl rfl nofun
        all_goals exact Step.idle _ rfl rfl rfl rfl rfl nofun
      · exact Step.idle _ rfl rfl rfl rfl rfl nofun
    · exact Step.idle _ rfl rfl rfl rfl rfl nofun

theorem handler_env (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (htr : i.sys.transmit = Network.transmit) :
    handler codec n i = ((handler codec n { i with env := ∅ }).1,
      i.env ∪ (handler codec n { i with env := ∅ }).2) := by
  obtain ⟨sys, env, ctx, evt⟩ := i
  simp only at htr
  cases evt with
  | interrupt =>
    simp only [handler, PBImplementation.handle, Async.Runtime.Input.atNodes,
      PBImplementation.handleHelper, PBImplementation.handleInterrupt]
    split_ifs
    · split
      · simp only [Async.Runtime.Procedures.atNodes_transmit, htr,
          LibraryFacts.transmitAll_node _ _ _ _ _ (Nat.le_refl _),
          Finset.empty_union]
      · simp
    · simp
  | message emsg esigs =>
    simp only [handler, PBImplementation.handle, Async.Runtime.Input.atNodes,
      PBImplementation.handleHelper, PBImplementation.handleMessage]
    split_ifs
    · simp
    split
    · simp only [PBImplementation.handlePropose]
      split_ifs
      · simp only [Async.Runtime.Procedures.atNodes_transmit, htr,
          transmitter_sendTo, Finset.empty_union]
      all_goals simp
    · simp only [PBImplementation.handleEcho]
      split
      · split_ifs
        · split
          · simp only [Async.Runtime.Procedures.atNodes_transmit, htr,
              transmitter_sendTo, Finset.empty_union]
          · simp
        all_goals simp
      · simp
    · simp

theorem dec_enc {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (m : Message) : codec.dec (codec.enc m) = some m := by
  have := hinv m
  simpa [Codec.invertibleFor] using this

theorem enc_injective {codec : Codec.Bytes Message}
    (hinv : Codec.Invertible codec) {a b : Message}
    (h : codec.enc a = codec.enc b) : a = b := by
  have ha := dec_enc hinv a
  rw [h, dec_enc hinv b] at ha
  exact (Option.some.inj ha).symm

noncomputable def sysv {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (honest : List Bool)
    (signed shared : Finset Envelope) : Network.API Nonce :=
  { Network.procedures crypto honest signed shared with
    verify := Network.verifyKey crypto honest
      (ProofBuilder.signedFilter codec signed),
    threshold := (Network.procedures crypto honest signed
      (ProofBuilder.signedFilter codec shared)).threshold }

theorem handler_filter {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (hinv : Codec.Invertible codec) (n : Node)
    (i : AInput) (honest : List Bool) (signed shared : Finset Envelope) :
    handler codec n
        { i with sys := Network.procedures crypto honest signed shared } =
      handler codec n
        { i with sys := sysv crypto codec honest signed shared } := by
  have hdecs : ∀ m, (codec.dec (codec.enc m)).isSome = true := fun m => by
    rw [dec_enc hinv]; rfl
  obtain ⟨sys, env, ctx, evt⟩ := i
  cases evt with
  | interrupt => rfl
  | message emsg esigs =>
    simp only [handler, PBImplementation.handle, Async.Runtime.Input.atNodes,
      PBImplementation.handleHelper, PBImplementation.handleMessage]
    split_ifs
    · rfl
    split
    · rename_i v p hdec
      have hd : (codec.dec emsg).isSome = true := by rw [hdec]; rfl
      simp only [PBImplementation.handlePropose, sysv,
        Async.Runtime.Procedures.atNodes, Async.Runtime.Threshold.atNodes,
        Network.procedures]
      simp only [PBLemmas.verifier_verifyKey_signedFilter codec crypto honest
        signed _ _ emsg hd]
      rfl
    · simp only [PBImplementation.handleEcho, sysv,
        Async.Runtime.Procedures.atNodes, Async.Runtime.Threshold.atNodes,
        Network.procedures,
        PBLemmas.verifier_verifyShareKey_signedFilter codec crypto honest shared
          _ _ _ (hdecs _),
        PBLemmas.combiner_combineKey_signedFilter codec crypto honest shared _
          _ (hdecs _)]
      rfl
    · rfl

theorem step_validEncoding {codec : Codec.Bytes Message} {n : Node}
    {i : AInput} {n' : Node} {buf : Network.Buffer}
    (h : Step codec n i n' buf) (henv : i.env = ∅) :
    ProofBuilder.TransmissionEncodingValidBuffer codec buf := by
  cases h with
  | idle => rw [henv]; intro tx htx; simp at htx
  | propose v p =>
    rw [henv]
    intro tx htx
    simp only [Finset.empty_union, Finset.mem_image, Finset.mem_range] at htx
    obtain ⟨d, -, rfl⟩ := htx
    refine ⟨⟨_, rfl⟩, fun k hk => ?_⟩
    simp only [proposeTx, List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    exact ⟨_, rfl⟩
  | echo emsg s v p =>
    rw [henv]
    intro tx htx
    simp only [Finset.empty_union, mem_echoBuf] at htx
    obtain ⟨-, rfl⟩ := htx
    refine ⟨⟨_, rfl⟩, fun k hk => ?_⟩
    simp only [echoTx, List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    exact ⟨_, rfl⟩
  | certify =>
    rw [henv]
    intro tx htx
    simp only [Finset.empty_union, mem_wakeBuf] at htx
    obtain ⟨-, rfl⟩ := htx
    refine ⟨⟨_, rfl⟩, fun k hk => ?_⟩
    simp [wakeTx] at hk
  | notify => rw [henv]; intro tx htx; simp at htx

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (hinv : Codec.Invertible codec) :
    ProofBuilder.ProgramHandleValid
      (ProofBuilder.networkProgram PBImplementation.leaf)
      PBImplementation.interface crypto codec Eq Eq := by
  have hdecs : ∀ m, (codec.dec (codec.enc m)).isSome = true := fun m => by
    rw [dec_enc hinv]; rfl
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed shared
  refine ⟨?_, ?_, ?_, nofun, ?_⟩
  · exact handler_env codec node
      { inputb with sys := Network.procedures crypto honest signed shared } rfl
  · exact step_validEncoding (handler_step codec node
      { inputb with sys := Network.procedures crypto honest signed shared,
                    env := ∅ } rfl rfl rfl) rfl
  · exact handler_filter crypto codec hinv node inputb honest signed shared
  · simp only [PBImplementation.interface, PBImplementation.interfaceHelper,
      Async.ProgramQuery.Input.atNodes, Async.ProgramQuery.Cryptography.atNodes,
      Async.Runtime.Threshold.atNodes, Network.procedures,
      PBLemmas.verifyThreshold_signedFilter codec crypto honest shared _
        (hdecs _)]

def interpretSender (params : List (Option PBAPI.Parameters)) : NodeID :=
  match params.filterMap id with
  | [] => 0
  | p :: _ => p.sender

theorem interpretSender_ok (params : List (Option PBAPI.Parameters))
    (h : _root_.ProofBuilder.Params.Agree PBAPI.Parameters.sender params)
    (i : Nat) (p : PBAPI.Parameters) (hp : HonestNode params i p) :
    p.sender = interpretSender params := by
  obtain ⟨s, hs⟩ := h
  rw [hs i p hp]
  have hmem : p ∈ params.filterMap id :=
    List.mem_filterMap.2 ⟨some p, List.mem_of_getElem? hp, rfl⟩
  unfold interpretSender
  cases hf : params.filterMap id with
  | nil => rw [hf] at hmem; simp at hmem
  | cons q _ =>
    have hq : q ∈ params.filterMap id := by rw [hf]; exact List.mem_cons_self
    obtain ⟨o, ho, hoq⟩ := List.mem_filterMap.1 hq
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ho
    simp only [id] at hoq
    subst hoq
    exact (hs k q hk).symm

def proposalOf (nodes : List (Option Node)) (s : NodeID) :
    Option (ByteArray × ByteArray) :=
  match nodes[s]? with
  | some (some n) => n.proposed
  | _ => none

def interpretExtra (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node) :
    AbstractPB.ExtraState :=
  { sender := interpretSender params,
    proposal := proposalOf st.nodes (interpretSender params) }

def absNode (n : Node) : AbstractPB.Node :=
  { echoed := n.echoed, cert := n.cert.map fun c => (c.1, c.2.1),
    notified := n.notified }

def interpretNode (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node)
    (id : NodeID) (n : Node) : AbstractPB.Node :=
  absNode n

def classify (n n' : Node) : AbstractPB.ExtraTransition :=
  if n'.proposed ≠ n.proposed then
    match n'.proposed with
    | some (v, p) => .propose v p
    | none => .noop
  else if n'.echoed ≠ n.echoed then
    match n'.echoed with
    | some (v, p) => .echo v p
    | none => .noop
  else if n'.cert ≠ n.cert then
    match n'.cert with
    | some (v, p, _) => .certify v p
    | none => .noop
  else if n'.notified ≠ n.notified then
    .notify
  else
    .noop

noncomputable def inp {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : Network.State Node) (ctx : PBAPI.Context) (evt : Event) : AInput :=
  { sys := Network.procedures crypto (Network.honestNodes st.nodes)
      st.sched.signed st.sched.shared,
    env := ∅, ctx := ctx, evt := evt }

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node)
    (tr : Network.Transition PBAPI.Context Nonce) :
    AbstractPB.ExtraTransition :=
  match tr with
  | .local_ dest ctx l =>
    match st.nodes[dest]? with
    | some (some n) => classify n (handler codec n (inp crypto st ctx
        (Network.transitionEvent crypto (.local_ dest ctx l)))).1
    | _ => .noop
  | .global _ => .noop

def notEchoed (st : Network.State Node) : List NodeID :=
  (List.range st.nodes.length).filter fun i =>
    match st.nodes[i]? with
    | some (some n) => n.echoed.isNone
    | _ => false

def uncollected (st : Network.State Node) (s : Node) : List NodeID :=
  (List.range st.nodes.length).filter fun i =>
    match st.nodes[i]? with
    | some (some n) => n.echoed.isSome && !PBImplementation.hasShare s.shares i
    | _ => false

def proposeEvent (codec : Codec.Bytes Message) (sender : NodeID)
    (v p : ByteArray) (i : NodeID) : Network.MessageEvent :=
  { dest := i, src := sender, msg := codec.enc (.propose v p),
    sigs := [.sig (codec.enc (.propose v p))] }

def echoEvent (codec : Codec.Bytes Message) (sender : NodeID)
    (v p : ByteArray) (j : NodeID) : Network.MessageEvent :=
  { dest := sender, src := j, msg := codec.enc (.echo j),
    sigs := [.share (codec.enc (.propose v p))] }

def wakeEvent (codec : Codec.Bytes Message) (sender : NodeID) :
    Network.MessageEvent :=
  { dest := sender, src := sender, msg := codec.enc (.echo sender), sigs := [] }

def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (task : AbstractPB.Task) (st : Network.State Node) :
    (Nat × Nat) × Network.Task :=
  let s := interpretSender params
  match task with
  | .notifyF => ((0, 0), .messageF (wakeEvent codec s))
  | .certifyF =>
    match st.nodes[s]? with
    | some (some sn) =>
      match sn.proposed with
      | some (v, p) =>
        match notEchoed st with
        | i :: _ =>
          (((notEchoed st).length, 0), .messageF (proposeEvent codec s v p i))
        | [] =>
          match uncollected st sn with
          | j :: _ =>
            ((0, (uncollected st sn).length),
              .messageF (echoEvent codec s v p j))
          | [] => ((0, 0), .messageF (wakeEvent codec s))
      | none => ((0, 0), .messageF (wakeEvent codec s))
    | _ => ((0, 0), .messageF (wakeEvent codec s))

structure Invar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (st : Network.State Node) : Prop where
  length : st.nodes.length = params.length
  params : ∀ i n, HonestNode st.nodes i n →
    n.params.sender = interpretSender params ∧
      n.params.dir.dir = crypto.directory addr ∧
      n.params.size = params.length ∧ n.params.id = i
  signed : ∀ i m n, Envelope.mk i m ∈ st.sched.signed →
    HonestNode st.nodes i n →
    ∃ v p, n.proposed = some (v, p) ∧ m = codec.enc (.propose v p)
  shared : ∀ i m n, Envelope.mk i m ∈ st.sched.shared →
    HonestNode st.nodes i n →
    ∃ v p, n.echoed = some (v, p) ∧ m = codec.enc (.propose v p)
  cert : ∀ i n v p ts, HonestNode st.nodes i n → n.cert = some (v, p, ts) →
    n.proposed = some (v, p) ∧
    Network.verifyThreshold crypto (Network.honestNodes st.nodes)
      st.sched.shared (codec.enc (.propose v p)) ts () = true

structure LiveInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (st : Network.State Node) : Prop where
  shared : ∀ i n v p, HonestNode st.nodes i n → n.echoed = some (v, p) →
    Envelope.mk i (codec.enc (.propose v p)) ∈ st.sched.shared
  shares : ∀ s v p, HonestNode st.nodes (interpretSender params) s →
    s.proposed = some (v, p) →
    ∀ j sh, s.shares.get? j = some sh → j < st.nodes.length ∧
      Network.verifyShare crypto (Network.honestNodes st.nodes) st.sched.shared
        j (codec.enc (.propose v p)) sh () = true
  combine : ∀ s, HonestNode st.nodes (interpretSender params) s →
    s.cert = none →
    s.shares.size < PBAPI.quorum params.length ∨
      s.shares.size < crypto.threshold
  proposals : ∀ s v p i n, HonestNode st.nodes (interpretSender params) s →
    s.proposed = some (v, p) → s.cert = none → HonestNode st.nodes i n →
    n.echoed = none →
    proposeEvent codec (interpretSender params) v p i ∈ st.sched.pendingm
  echoes : ∀ s v p j n, HonestNode st.nodes (interpretSender params) s →
    s.proposed = some (v, p) → s.cert = none → HonestNode st.nodes j n →
    n.echoed = some (v, p) → PBImplementation.hasShare s.shares j = false →
    echoEvent codec (interpretSender params) v p j ∈ st.sched.pendingm
  wake : ∀ s, HonestNode st.nodes (interpretSender params) s →
    s.cert.isSome = true → s.notified = false →
    wakeEvent codec (interpretSender params) ∈ st.sched.pendingm
  signedProposal : ∀ s v p, HonestNode st.nodes (interpretSender params) s →
    s.proposed = some (v, p) →
    Envelope.mk (interpretSender params) (codec.enc (.propose v p)) ∈
      st.sched.signed
  echoedProposal : ∀ s j n v p, HonestNode st.nodes (interpretSender params) s →
    HonestNode st.nodes j n → n.echoed = some (v, p) →
    s.proposed = some (v, p)
  proposer : ∀ i n, HonestNode st.nodes i n → n.proposed.isSome = true →
    i = interpretSender params
  noShares : ∀ s, HonestNode st.nodes (interpretSender params) s →
    s.proposed = none → s.shares = ∅
  pattern : Network.honestNodes st.nodes = params.map Option.isSome

abbrev Route (Nonce : Type) :=
  ProofBuilder.Route PBAPI.Parameters Node AbstractPB.ExtraState
    AbstractPB.ExtraTransition AbstractPB.Node Message PBAPI.Context Nonce
    AbstractPB.Task (Nat × Nat)

noncomputable def refinement {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members) : Route Nonce :=
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition,
    measure := measure_,
    Invar := fun codec params st =>
      Invar crypto addr codec params st ∧ LiveInvar crypto codec params st }

def privateCall {Nonce : Type} (crypto : Cryptosystem Nonce) :
    AbstractPB.PrivateCall :=
  {}

theorem interpretNodes_eq (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node) :
    ProofBuilder.interpretNodes interpretNode codec params st =
      st.nodes.map (Option.map absNode) := by
  apply List.ext_getElem
  · simp [ProofBuilder.interpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen,
        List.getElem_map]
    split <;> simp_all [interpretNode]

abbrev interp (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node) :
    AbstractPB.State :=
  ProofBuilder.interpretStateExtra codec params interpretExtra interpretNode st

theorem interp_nodes (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node) :
    (interp codec params st).nodes = st.nodes.map (Option.map absNode) :=
  interpretNodes_eq codec params st

theorem interp_extra (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node) :
    (interp codec params st).extra = interpretExtra codec params st :=
  rfl

theorem combined_of_verifyThreshold {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (shared : Finset Envelope) (msg ts : Network.Message)
    (h : Network.verifyThreshold crypto honest shared msg ts () = true) :
    ts = crypto.combined msg := by
  unfold Network.verifyThreshold at h
  simp only [decide_eq_true_eq] at h
  exact h.1

theorem certifiable_of_verifyThreshold {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message}
    (hinv : Codec.Invertible codec) (params : List (Option PBAPI.Parameters))
    (st : Network.State Node) (hI : Invar crypto addr codec params st)
    (v p ts : ByteArray)
    (h : Network.verifyThreshold crypto (Network.honestNodes st.nodes)
      st.sched.shared (codec.enc (.propose v p)) ts () = true) :
    AbstractPB.Certifiable crypto (interp codec params st) (v, p) := by
  unfold Network.verifyThreshold at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨-, S, hcard, hS⟩ := h
  unfold AbstractPB.Certifiable
  have hsub : S ⊆ AbstractPB.echoers (interp codec params st) (v, p) ∪
      AbstractPB.dishonest (interp codec params st) := by
    intro i hi
    obtain ⟨hlt, hsh⟩ := hS i hi
    have hlt' : i < st.nodes.length := by simpa [Network.honestNodes] using hlt
    simp only [Finset.mem_union, AbstractPB.echoers, AbstractPB.dishonest,
      Finset.mem_filter, Finset.mem_range, interp_nodes, List.length_map,
      List.getElem?_map]
    cases hx : st.nodes[i]'hlt' with
    | some m =>
      left
      have hm : HonestNode st.nodes i m := by
        unfold HonestNode; rw [List.getElem?_eq_getElem hlt', hx]
      have hh : (Network.honestNodes st.nodes)[i]! = true := by
        simp [Network.honestNodes, List.getElem?_eq_getElem hlt', hx]
      obtain ⟨v', p', he, hm'⟩ := hI.shared i _ m (hsh hh) hm
      obtain ⟨rfl, rfl⟩ : v = v' ∧ p = p' := by
        have := enc_injective hinv hm'
        simp only [PBImplementation.Message.propose.injEq] at this
        exact this
      refine ⟨hlt', absNode m, ?_, he⟩
      rw [honestNode_map]
      exact ⟨m, hm, rfl⟩
    | none =>
      right
      refine ⟨hlt', ?_⟩
      rw [List.getElem?_eq_getElem hlt', hx]
      rfl
  calc crypto.threshold ≤ S.card := hcard
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _

theorem verifyThreshold_of_certifiable {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node)
    (hL : LiveInvar crypto codec params st) (v p : ByteArray)
    (hc : AbstractPB.Certifiable crypto (interp codec params st) (v, p)) :
    Network.verifyThreshold crypto (Network.honestNodes st.nodes)
      st.sched.shared (codec.enc (.propose v p))
      (crypto.combined (codec.enc (.propose v p))) () = true := by
  unfold Network.verifyThreshold
  simp only [decide_eq_true_eq]
  refine ⟨trivial, AbstractPB.echoers (interp codec params st) (v, p) ∪
    AbstractPB.dishonest (interp codec params st), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint
      (AbstractPB.echoers_disjoint_dishonest _ _)]
    exact hc
  · intro i hi
    simp only [Finset.mem_union, AbstractPB.echoers, AbstractPB.dishonest,
      Finset.mem_filter, Finset.mem_range, interp_nodes, List.length_map,
      List.getElem?_map] at hi
    rcases hi with ⟨hlt, m, hm, he⟩ | ⟨hlt, hd⟩
    · obtain ⟨n, hn, rfl⟩ := honestNode_map.1 hm
      refine ⟨by simpa [Network.honestNodes] using hlt, fun _ => ?_⟩
      exact hL.shared i n v p hn he
    · refine ⟨by simpa [Network.honestNodes] using hlt, fun hh => ?_⟩
      exfalso
      cases hx : st.nodes[i]'hlt with
      | some m =>
        rw [List.getElem?_eq_getElem hlt, hx] at hd
        simp at hd
      | none =>
        have : (Network.honestNodes st.nodes)[i]! = false := by
          simp [Network.honestNodes, List.getElem?_eq_getElem hlt, hx]
        rw [this] at hh
        cases hh

theorem nsys_inp {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} {codec : Codec.Bytes Message}
    {params : List (Option PBAPI.Parameters)} {st : Network.State Node}
    (hI : Invar crypto addr codec params st) {dest : NodeID} {n : Node}
    (hn : HonestNode st.nodes dest n) (ctx : PBAPI.Context) (evt : Event) :
    nsys n (inp crypto st ctx evt) = Network.nodeProcedures crypto n.params.dir
      (Network.honestNodes st.nodes) st.sched.signed st.sched.shared := by
  obtain ⟨-, hd, hz, -⟩ := hI.params dest n hn
  exact Network.procedures_atNodes crypto _ _ _ _ hd.symm (by
    show n.params.size = _
    rw [hz, ← hI.length]; simp [Network.honestNodes])

theorem nextState_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (st : Network.State Node) (dest : NodeID)
    (ctx : PBAPI.Context) (l : Network.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes dest n) :
    Network.nextState crypto addr (handler codec) st (.local_ dest ctx l) =
      { sched := Network.schedTransmit crypto addr
          (Network.schedHandle st.sched (.local_ dest ctx l))
          (handler codec n (inp crypto st ctx
            (Network.transitionEvent crypto (.local_ dest ctx l)))).2 dest,
        nodes := st.nodes.set dest (some (handler codec n (inp crypto st ctx
            (Network.transitionEvent crypto (.local_ dest ctx l)))).1) } := by
  have hok : Network.TransitionOk st (.local_ dest ctx l) := ⟨hn.lt, hn.isSome⟩
  unfold Network.nextState
  have hg : ∀ h, st.nodes[dest]!.get h = n := fun h =>
    HonestNode.get hn ⟨hn.lt, h⟩
  simp only [not_not.mpr hok, ↓reduceDIte, hg]
  rfl

theorem sched_signed {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} (sched : Network.Schedule)
    (tr : Network.Transition PBAPI.Context Nonce) (buf : Network.Buffer)
    (d : NodeID) :
    (Network.schedTransmit crypto addr (Network.schedHandle sched tr)
      buf d).signed = sched.signed ∪ Network.sealMessages buf d := by
  unfold Network.schedTransmit Network.schedHandle
  split <;> rfl

theorem sched_shared {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} (sched : Network.Schedule)
    (tr : Network.Transition PBAPI.Context Nonce) (buf : Network.Buffer)
    (d : NodeID) :
    (Network.schedTransmit crypto addr (Network.schedHandle sched tr)
      buf d).shared = sched.shared ∪ Network.sealShares buf d := by
  unfold Network.schedTransmit Network.schedHandle
  split <;> rfl

theorem nextState_frame {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (st : Network.State Node)
    (tr : Network.Transition PBAPI.Context Nonce)
    (h : ¬ Network.TransitionOk st tr ∨ ∃ g, tr = .global g) :
    (Network.nextState crypto addr (handler codec) st tr).nodes = st.nodes ∧
    (Network.nextState crypto addr (handler codec) st tr).sched.signed =
      st.sched.signed ∧
    (Network.nextState crypto addr (handler codec) st tr).sched.shared =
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

theorem honestNode_set {nodes : List (Option Node)} {dest i : Nat}
    {n' m : Node} (hd : dest < nodes.length) :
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

theorem honest_set {nodes : List (Option Node)} {dest : Nat} {n n' : Node}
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

structure StepFacts {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : Network.State Node) (d : NodeID)
    (n n' : Node) (buf : Network.Buffer) : Prop where
  params : n'.params = n.params
  proposed : ∀ x, n.proposed = some x → n'.proposed = some x
  echoed : ∀ x, n.echoed = some x → n'.echoed = some x
  signed : ∀ e ∈ Network.sealMessages buf d,
    ∃ v p, n'.proposed = some (v, p) ∧ e.msg = codec.enc (.propose v p)
  shared : ∀ e ∈ Network.sealShares buf d,
    ∃ v p, n'.echoed = some (v, p) ∧ e.msg = codec.enc (.propose v p)
  cert : ∀ v p ts, n'.cert = some (v, p, ts) → n.cert = some (v, p, ts) ∨
    (n'.proposed = some (v, p) ∧
      Network.verifyThreshold crypto (Network.honestNodes st.nodes)
        st.sched.shared (codec.enc (.propose v p)) ts () = true)

theorem sealMessages_wake (codec : Codec.Bytes Message) (n : Node)
    (d : NodeID) (e : Envelope)
    (he : e ∈ Network.sealMessages (wakeBuf codec n) d) : False := by
  rw [Network.mem_sealMessages] at he
  obtain ⟨-, tx, htx, hsig⟩ := he
  obtain ⟨-, rfl⟩ := mem_wakeBuf.1 htx
  simp [wakeTx] at hsig

theorem sealShares_wake (codec : Codec.Bytes Message) (n : Node) (d : NodeID)
    (e : Envelope) (he : e ∈ Network.sealShares (wakeBuf codec n) d) :
    False := by
  rw [Network.mem_sealShares] at he
  obtain ⟨-, tx, htx, hsig⟩ := he
  obtain ⟨-, rfl⟩ := mem_wakeBuf.1 htx
  simp [wakeTx] at hsig

theorem step_facts {Nonce : Type} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes Message} {st : Network.State Node}
    {ctx : PBAPI.Context} {evt : Event} {n n' : Node} {buf : Network.Buffer}
    (d : NodeID) (h : Step codec n (inp crypto st ctx evt) n' buf) :
    StepFacts crypto codec st d n n' buf := by
  cases h with
  | idle n' hpa hpr hec hce =>
    refine ⟨hpa, fun x hx => hpr ▸ hx, fun x hx => hec ▸ hx, ?_, ?_, ?_⟩
    · intro e he
      simp [Network.mem_sealMessages, inp] at he
    · intro e he
      simp [Network.mem_sealShares, inp] at he
    · intro v p ts hc; left; rw [← hce]; exact hc
  | propose v p hevt hid hprop hctx =>
    refine ⟨rfl, ?_, fun x hx => hx, ?_, ?_, ?_⟩
    · intro x hx; rw [hprop] at hx; cases hx
    · intro e he
      rw [Network.mem_sealMessages] at he
      obtain ⟨-, tx, htx, hsig⟩ := he
      simp only [inp, Finset.empty_union, Finset.mem_image,
        Finset.mem_range] at htx
      obtain ⟨k, -, rfl⟩ := htx
      simp only [proposeTx, List.mem_singleton,
        Network.LazySignature.sig.injEq] at hsig
      exact ⟨v, p, rfl, hsig⟩
    · intro e he
      rw [Network.mem_sealShares] at he
      obtain ⟨-, tx, htx, hsig⟩ := he
      simp only [inp, Finset.empty_union, Finset.mem_image,
        Finset.mem_range] at htx
      obtain ⟨k, -, rfl⟩ := htx
      simp [proposeTx] at hsig
    · intro v' p' ts hc; left; exact hc
  | echo emsg s v p hevt hdec hecho hver hev =>
    refine ⟨rfl, fun x hx => hx, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hecho] at hx; cases hx
    · intro e he
      rw [Network.mem_sealMessages] at he
      obtain ⟨-, tx, htx, hsig⟩ := he
      simp only [inp, Finset.empty_union, mem_echoBuf] at htx
      obtain ⟨-, rfl⟩ := htx
      simp [echoTx] at hsig
    · intro e he
      rw [Network.mem_sealShares] at he
      obtain ⟨-, tx, htx, hsig⟩ := he
      simp only [inp, Finset.empty_union, mem_echoBuf] at htx
      obtain ⟨-, rfl⟩ := htx
      simp only [echoTx, List.mem_singleton,
        Network.LazySignature.share.injEq] at hsig
      exact ⟨v, p, rfl, hsig⟩
    · intro v' p' ts hc; left; exact hc
  | certify s j v p ts hid hprop hcert hcomb =>
    refine ⟨rfl, fun x hx => hx, fun x hx => hx, ?_, ?_, ?_⟩
    · intro e he
      simp only [inp, Finset.empty_union] at he
      exact (sealMessages_wake codec n d e he).elim
    · intro e he
      simp only [inp, Finset.empty_union] at he
      exact (sealShares_wake codec n d e he).elim
    · intro v' p' ts' hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      right
      exact ⟨hprop, Network.combineKey_verifyThreshold _ _ _ _ _ _ hcomb⟩
  | notify emsg esigs hevt hcert =>
    refine ⟨rfl, fun x hx => hx, fun x hx => hx, ?_, ?_, ?_⟩
    · intro e he
      simp [Network.mem_sealMessages, inp] at he
    · intro e he
      simp [Network.mem_sealShares, inp] at he
    · intro v p ts hc; left; exact hc

theorem invar_congr {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} {params : List (Option PBAPI.Parameters)}
    {st st' : Network.State Node} (hn : st'.nodes = st.nodes)
    (hs : st'.sched.signed = st.sched.signed)
    (hh : st'.sched.shared = st.sched.shared)
    (hI : Invar crypto addr codec params st) :
      Invar crypto addr codec params st' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI
  rw [← hn, ← hs] at *
  rw [← hh] at *
  exact ⟨h1, h2, h3, h4, h5⟩

theorem invar_step {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} {params : List (Option PBAPI.Parameters)}
    {st : Network.State Node} {dest : NodeID} {n n' : Node}
    {buf : Network.Buffer} {tr : Network.Transition PBAPI.Context Nonce}
    (hI : Invar crypto addr codec params st) (hn : HonestNode st.nodes dest n)
    (hf : StepFacts crypto codec st dest n n' buf) :
      Invar crypto addr codec params
      { sched := Network.schedTransmit crypto addr
          (Network.schedHandle st.sched tr) buf dest,
        nodes := st.nodes.set dest (some n') } := by
  have hd := hn.lt
  have hhon := honest_set (n' := n') hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_set]; exact hI.length
  · intro i m hm
    rcases (honestNode_set hd).1 hm with ⟨rfl, rfl⟩ | ⟨-, hm⟩
    · rw [hf.params]; exact hI.params _ _ hn
    · exact hI.params i m hm
  · intro i msg m he hm
    simp only [sched_signed, Finset.mem_union] at he
    rcases (honestNode_set hd).1 hm with ⟨rfl, rfl⟩ | ⟨hne, hm⟩
    · rcases he with he | he
      · obtain ⟨v, p, hp, rfl⟩ := hI.signed _ _ _ he hn
        exact ⟨v, p, hf.proposed _ hp, rfl⟩
      · exact hf.signed _ he
    · rcases he with he | he
      · exact hI.signed _ _ _ he hm
      · exact absurd ((Network.mem_sealMessages _ _ _).1 he).1 hne
  · intro i msg m he hm
    simp only [sched_shared, Finset.mem_union] at he
    rcases (honestNode_set hd).1 hm with ⟨rfl, rfl⟩ | ⟨hne, hm⟩
    · rcases he with he | he
      · obtain ⟨v, p, hp, rfl⟩ := hI.shared _ _ _ he hn
        exact ⟨v, p, hf.echoed _ hp, rfl⟩
      · exact hf.shared _ he
    · rcases he with he | he
      · exact hI.shared _ _ _ he hm
      · exact absurd ((Network.mem_sealShares _ _ _).1 he).1 hne
  · intro i m v p ts hm hc
    simp only [hhon, sched_shared]
    have hsub : st.sched.shared ⊆
        st.sched.shared ∪ Network.sealShares buf dest :=
      Finset.subset_union_left
    rcases (honestNode_set hd).1 hm with ⟨rfl, rfl⟩ | ⟨-, hm⟩
    · rcases hf.cert v p ts hc with hc | ⟨hp, hv⟩
      · obtain ⟨hp, hv⟩ := hI.cert _ _ _ _ _ hn hc
        exact ⟨hf.proposed _ hp, PBLemmas.verifyThreshold_mono _ _ hsub _ _ hv⟩
      · exact ⟨hp, PBLemmas.verifyThreshold_mono _ _ hsub _ _ hv⟩
    · obtain ⟨hp, hv⟩ := hI.cert _ _ _ _ _ hm hc
      exact ⟨hp, PBLemmas.verifyThreshold_mono _ _ hsub _ _ hv⟩

theorem step_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : Network.State Node)
    (ctx : PBAPI.Context)
    (evt : Event) (n : Node) : Step codec n (inp crypto st ctx evt)
      (handler codec n (inp crypto st ctx evt)).1
      (handler codec n (inp crypto st ctx evt)).2 :=
  handler_step codec n _ rfl rfl rfl

theorem not_ok_cases {Nonce : Type} (st : Network.State Node)
    (tr : Network.Transition PBAPI.Context Nonce)
    (hc : ¬ ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n) :
    ¬ Network.TransitionOk st tr ∨ ∃ g, tr = .global g := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact Or.inr ⟨g, rfl⟩
  · left
    intro hok
    obtain ⟨n, hn⟩ := honestNode_iff_guard.2 hok
    exact hc ⟨dest, ctx, l, n, rfl, hn⟩

theorem invar_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (st : Network.State Node) (tr : Network.Transition PBAPI.Context Nonce)
    (hI : Invar crypto addr codec params st) : Invar crypto addr codec params
      (Network.nextState crypto addr (handler codec) st tr) := by
  by_cases hc : ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n
  · obtain ⟨dest, ctx, l, n, rfl, hn⟩ := hc
    rw [nextState_ok crypto (addr := addr) codec st dest ctx l n hn]
    have hs := step_at crypto codec st ctx
      (Network.transitionEvent crypto (.local_ dest ctx l)) n
    generalize handler codec n _ = r at hs ⊢
    obtain ⟨n', buf⟩ := r
    exact invar_step hI hn (step_facts dest hs)
  · obtain ⟨h1, h2, h3⟩ := nextState_frame crypto (addr := addr) codec st tr
      (not_ok_cases st tr hc)
    exact invar_congr h1 h2 h3 hI

theorem handler_notified (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (emsg : ByteArray) (esigs : List ByteArray)
    (hevt : i.evt = .message emsg esigs) (hc : n.cert.isSome = true) :
    (handler codec n i).1.notified = true := by
  obtain ⟨sys, env, ctx, evt⟩ := i
  simp only at hevt
  subst hevt
  simp [handler, Async.Runtime.Input.atNodes,
    PBImplementation.handle, PBImplementation.handleHelper,
    PBImplementation.handleMessage, hc]

theorem handler_echoes (codec : Codec.Bytes Message)
    (hinv : Codec.Invertible codec) (n : Node) (i : AInput) (v p sg : ByteArray)
    (hevt : i.evt = .message (codec.enc (.propose v p)) [sg])
    (hc : n.cert = none) (he : n.echoed = none)
    (hver : (nsys n i).verify n.params.sender (codec.enc (.propose v p)) sg () =
        true) (hev : i.ctx.ev v p = true) :
    (handler codec n i).1.echoed = some (v, p) := by
  obtain ⟨sys, env, ctx, evt⟩ := i
  simp only [nsys, Async.Runtime.Procedures.atNodes_verify] at hevt hver hev
  subst hevt
  simp [handler, Async.Runtime.Input.atNodes,
    PBImplementation.handle, PBImplementation.handleHelper,
    PBImplementation.handleMessage, hc, dec_enc hinv,
    PBImplementation.handlePropose, he, hver, hev]

theorem handler_collects (codec : Codec.Bytes Message)
    (hinv : Codec.Invertible codec) (n : Node) (i : AInput)
    (v p sh : ByteArray) (j : NodeID)
    (hevt : i.evt = .message (codec.enc (.echo j)) [sh])
    (hc : n.cert = none) (hp : n.proposed = some (v, p))
    (hid : n.params.id = n.params.sender) (hj : j < n.params.size)
    (hs : PBImplementation.hasShare n.shares j = false)
    (hver : (nsys n i).threshold.verifyShare j (codec.enc (.propose v p)) sh
      () = true) : (handler codec n i).1.cert.isSome = true ∨
      PBImplementation.hasShare (handler codec n i).1.shares j = true := by
  obtain ⟨sys, env, ctx, evt⟩ := i
  simp only [nsys, Async.Runtime.Procedures.atNodes_threshold,
    Async.Runtime.Threshold.atNodes_verifyShare] at hevt hver
  subst hevt
  simp only [handler, Async.Runtime.Input.atNodes,
    PBImplementation.handle, PBImplementation.handleHelper,
    PBImplementation.handleMessage, hc, dec_enc hinv,
    PBImplementation.handleEcho, hp, hid, hj, hs, Option.isSome_none]
  simp [hver]
  split_ifs
  · split <;> simp [PBImplementation.hasShare, contains_insert_self]
  · simp [PBImplementation.hasShare, contains_insert_self]

theorem handler_shares (codec : Codec.Bytes Message) (n : Node) (i : AInput) :
    (handler codec n i).1.shares = n.shares ∨
    ∃ j sh v p, n.proposed = some (v, p) ∧ j < n.params.size ∧
      PBImplementation.hasShare n.shares j = false ∧
      (nsys n i).threshold.verifyShare j (codec.enc (.propose v p)) sh () =
        true ∧ (handler codec n i).1.shares = n.shares.insert j sh ∧
      ((handler codec n i).1.cert = none →
        PBAPI.quorum n.params.size ≤ n.shares.size + 1 →
        (nsys n i).threshold.combine (codec.enc (.propose v p))
          (n.shares.insert j sh) = none) := by
  obtain ⟨sys, env, ctx, evt⟩ := i
  cases evt with
  | interrupt =>
    left
    simp only [handler, Async.Runtime.Input.atNodes,
      PBImplementation.handle, PBImplementation.handleHelper,
      PBImplementation.handleInterrupt]
    split_ifs
    · split <;> rfl
    · rfl
  | message emsg esigs =>
    simp only [handler, Async.Runtime.Input.atNodes,
      PBImplementation.handle, PBImplementation.handleHelper,
      PBImplementation.handleMessage]
    split_ifs with hcs
    · left; rfl
    split
    · left
      simp only [PBImplementation.handlePropose]
      split_ifs <;> rfl
    · rename_i j hdec
      simp only [PBImplementation.handleEcho]
      split
      · rename_i v p hp
        split_ifs with hc hv hq
        · simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
            decide_eq_true_eq, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨⟨-, hcn⟩, hl⟩, hj⟩, hs⟩ := hc
          right
          refine ⟨j, esigs[0]!, v, p, hp, hj, hs, hv, ?_, ?_⟩
          · split <;> rfl
          · split
            · simp
            · rename_i hcomb; intro _ _; exact hcomb
        · simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
            decide_eq_true_eq, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨⟨-, hcn⟩, hl⟩, hj⟩, hs⟩ := hc
          right
          refine ⟨j, esigs[0]!, v, p, hp, hj, hs, hv, rfl, ?_⟩
          intro _ h
          rw [size_insert_of_contains_false _ _ _ hs] at hq; omega
        · left; rfl
        · left; rfl
      · left; rfl
    · left; rfl

def Delivers {Nonce : Type} (tr : Network.Transition PBAPI.Context Nonce)
    (e : Network.MessageEvent) : Prop :=
  match tr with
  | .local_ dest _ (.message src msg presigs) =>
    dest = e.dest ∧ src = e.src ∧ msg = e.msg ∧
      Network.presigsMessages presigs = e.sigs
  | _ => False

theorem fair_iff {Nonce : Type} (e : Network.MessageEvent)
    (st : Network.State Node) (tr : Network.Transition PBAPI.Context Nonce) :
    SimpleNetwork.Fair (.messageF e) st tr ↔
      (e ∈ st.sched.pendingm → Delivers tr e) := by
  rcases tr with g | ⟨d, c, l⟩
  · rfl
  · cases l <;> rfl

theorem mem_schedHandle {Nonce : Type} (sched : Network.Schedule)
    (tr : Network.Transition PBAPI.Context Nonce) (e : Network.MessageEvent)
    (he : e ∈ sched.pendingm) (hd : ¬ Delivers tr e) :
    e ∈ (Network.schedHandle sched tr).pendingm := by
  unfold Network.schedHandle
  split
  · simp only [Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨he, ?_⟩
    rintro rfl
    exact hd ⟨rfl, rfl, rfl, rfl⟩
  · exact he

theorem pending_kept {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (st : Network.State Node)
    (tr : Network.Transition PBAPI.Context Nonce) (e : Network.MessageEvent)
    (he : e ∈ st.sched.pendingm) (hd : ¬ Delivers tr e) :
    e ∈
      (Network.nextState crypto addr (handler codec) st tr).sched.pendingm := by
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

theorem mem_pending_transmit {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members) (sched : Network.Schedule)
    (tr : Network.Transition PBAPI.Context Nonce) (buf : Network.Buffer)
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

theorem presigs_single {Nonce : Type} (presigs : List (LazySignature × Nonce))
    (x : LazySignature) (h : Network.presigsMessages presigs = [x]) :
    ∃ nonce, presigs = [(x, nonce)] := by
  match presigs, h with
  | [(y, nc)], h =>
    simp [Network.presigsMessages, Dafny.Seq.gen] at h
    exact ⟨nc, by rw [h]⟩
  | [], h => simp [Network.presigsMessages, Dafny.Seq.gen] at h
  | _ :: _ :: _, h => simp [Network.presigsMessages, Dafny.Seq.gen] at h

theorem event_sig {Nonce : Type} (crypto : Cryptosystem Nonce) (d : NodeID)
    (ctx : PBAPI.Context) (src : NodeID) (msg m : ByteArray) (nc : Nonce) :
    Network.transitionEvent crypto
      (.local_ d ctx (.message src msg [(.sig m, nc)])) =
      .message msg [crypto.sig (src, m, nc)] := by
  simp [Network.transitionEvent, Network.signMessages, Dafny.Seq.gen]

theorem event_share {Nonce : Type} (crypto : Cryptosystem Nonce) (d : NodeID)
    (ctx : PBAPI.Context) (src : NodeID) (msg m : ByteArray) (nc : Nonce) :
    Network.transitionEvent crypto
      (.local_ d ctx (.message src msg [(.share m, nc)])) =
      .message msg [crypto.share (src, m, nc)] := by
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

theorem mem_notEchoed (st : Network.State Node) (i : NodeID) :
    i ∈ notEchoed st ↔ ∃ n, HonestNode st.nodes i n ∧ n.echoed = none := by
  unfold notEchoed
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨-, hm⟩
    split at hm
    · rename_i n hx
      exact ⟨n, hx, by simpa using hm⟩
    · simp at hm
  · rintro ⟨n, hn, he⟩
    refine ⟨hn.lt, ?_⟩
    unfold HonestNode at hn
    simp [hn, he]

theorem mem_uncollected (st : Network.State Node) (s : Node) (i : NodeID) :
    i ∈ uncollected st s ↔ ∃ n, HonestNode st.nodes i n ∧
      n.echoed.isSome = true ∧
        PBImplementation.hasShare s.shares i = false := by
  unfold uncollected
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨-, hm⟩
    split at hm
    · rename_i n hx
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
      exact ⟨n, hx, hm⟩
    · simp at hm
  · rintro ⟨n, hn, he, hs⟩
    refine ⟨hn.lt, ?_⟩
    unfold HonestNode at hn
    simp [hn, he, hs]

theorem notEchoed_shrink {st st' : Network.State Node}
    (hlen : st'.nodes.length = st.nodes.length)
    (h : ∀ i n', HonestNode st'.nodes i n' → n'.echoed = none →
      ∃ n, HonestNode st.nodes i n ∧ n.echoed = none) :
    notEchoed st' = notEchoed st ∨
      (notEchoed st').length < (notEchoed st).length := by
  have key : ∀ i, i ∈ notEchoed st' → i ∈ notEchoed st := by
    intro i hi
    rw [mem_notEchoed] at hi ⊢
    obtain ⟨n', hn', he⟩ := hi
    exact h i n' hn' he
  unfold notEchoed at key ⊢
  rw [hlen] at key ⊢
  apply filter_shrink
  intro i hi hq
  exact (List.mem_filter.1 (key i (List.mem_filter.2 ⟨hi, hq⟩))).2

theorem uncollected_shrink {st st' : Network.State Node} {s s' : Node}
    (hlen : st'.nodes.length = st.nodes.length)
    (h : ∀ i n', HonestNode st'.nodes i n' → n'.echoed.isSome = true →
      PBImplementation.hasShare s'.shares i = false →
      ∃ n, HonestNode st.nodes i n ∧ n.echoed.isSome = true ∧
        PBImplementation.hasShare s.shares i = false) :
    uncollected st' s' = uncollected st s ∨
      (uncollected st' s').length < (uncollected st s).length := by
  have key : ∀ i, i ∈ uncollected st' s' → i ∈ uncollected st s := by
    intro i hi
    rw [mem_uncollected] at hi ⊢
    obtain ⟨n', hn', he, hs⟩ := hi
    exact h i n' hn' he hs
  unfold uncollected at key ⊢
  rw [hlen] at key ⊢
  apply filter_shrink
  intro i hi hq
  exact (List.mem_filter.1 (key i (List.mem_filter.2 ⟨hi, hq⟩))).2

theorem count_eq_card (l : List (Option Node)) :
    (l.map Option.isSome).count true =
      ((Finset.range l.length).filter fun i => ∃ n, HonestNode l i n).card := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.map_append, List.count_append, ih, List.length_append,
      List.length_singleton, Finset.range_add_one, Finset.filter_insert]
    have hnot : l.length ∉ (Finset.range l.length).filter
        fun i => ∃ n, HonestNode (l ++ [a]) i n := by simp
    have hfe : ((Finset.range l.length).filter
        fun i => ∃ n, HonestNode (l ++ [a]) i n) =
        (Finset.range l.length).filter fun i => ∃ n, HonestNode l i n := by
      apply Finset.filter_congr
      intro i hi
      simp only [Finset.mem_range] at hi
      unfold HonestNode
      rw [List.getElem?_append_left hi]
    have hlast : (∃ n, HonestNode (l ++ [a]) l.length n) ↔ a.isSome = true := by
      unfold HonestNode
      rw [List.getElem?_append_right (Nat.le_refl _)]
      cases a <;> simp
    rw [hfe]
    split_ifs with hc
    · rw [Finset.card_insert_of_notMem (by simp), ← hfe]
      have := hlast.1 hc
      simp [this]
    · have : a.isSome = false := by simpa using mt hlast.2 hc
      simp [this]

theorem hasShare_false_iff (shares : Dafny.Map NodeID ByteArray) (j : NodeID) :
    PBImplementation.hasShare shares j = false ↔ j ∉ shares := by
  simp [PBImplementation.hasShare, Dafny.Map.mem_iff_contains]

theorem hasShare_insert (shares : Dafny.Map NodeID ByteArray) (k : NodeID)
    (sh : ByteArray) (j : NodeID)
    (h : PBImplementation.hasShare shares j = true) :
    PBImplementation.hasShare (shares.insert k sh) j = true := by
  unfold PBImplementation.hasShare at h ⊢
  by_cases hjk : j = k
  · subst hjk; exact contains_insert_self _ _ _
  · rw [contains_insert_of_ne _ _ _ _ hjk, h]

theorem verifyShare_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) {shared shared' : Finset Envelope}
    (hsub : shared ⊆ shared') (src : NodeID) (msg s : ByteArray)
    (h : Network.verifyShare crypto honest shared src msg s () = true) :
    Network.verifyShare crypto honest shared' src msg s () = true := by
  unfold Network.verifyShare at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  exact ⟨h.1, fun hh => hsub (h.2 hh)⟩

theorem combine_none_lt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (shared : Finset Envelope) (msg : ByteArray)
    (shares : Dafny.Map NodeID ByteArray)
    (h : Network.combine crypto honest shared msg shares = none)
    (hv : ∀ j sh, shares.get? j = some sh → j < honest.length ∧
      Network.verifyShare crypto honest shared j msg sh () = true) :
    shares.size < crypto.threshold := by
  unfold Network.combine at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hlt
    have hf : (shares.keys.filter fun i => i < honest.length ∧
        ∃ s, shares.get? i = some s ∧
          Network.verifyShare crypto honest shared i msg s () = true) =
            shares.keys := by
      apply Finset.filter_true_of_mem
      intro i hi
      rw [Dafny.Map.mem_keys, Dafny.Map.mem_iff_get?_isSome,
        Option.isSome_iff_exists] at hi
      obtain ⟨sh, hsh⟩ := hi
      exact ⟨(hv i sh hsh).1, sh, hsh, (hv i sh hsh).2⟩
    rw [hf, ← Dafny.Map.size_eq_card_keys] at hlt
    omega

theorem step_summary {codec : Codec.Bytes Message} {n : Node} {i : AInput}
    {n' : Node} {buf : Network.Buffer} (h : Step codec n i n' buf) :
    (n'.proposed = n.proposed ∨ ∃ v p, n.proposed = none ∧
      n'.proposed = some (v, p) ∧ i.evt = .interrupt ∧
      n.params.id = n.params.sender ∧
      ∀ d < n.params.size, proposeTx codec n.params.dir v p d ∈ buf) ∧
    (n'.echoed = n.echoed ∨ ∃ v p emsg sg, n.echoed = none ∧
      n'.echoed = some (v, p) ∧
      (n.params.sender < n.params.size → echoTx codec n v p ∈ buf) ∧
      i.evt = .message emsg [sg] ∧ codec.dec emsg = some (.propose v p) ∧
      (nsys n i).verify n.params.sender emsg sg () = true) ∧
    (n'.cert = n.cert ∨ (n.cert = none ∧ n.params.id = n.params.sender ∧
      (n.params.sender < n.params.size → wakeTx codec n ∈ buf))) ∧
    (n'.notified = n.notified ∨ n'.notified = true) ∧ n'.params = n.params := by
  cases h with
  | idle n' hpa hpr hec hce hnot =>
    exact ⟨Or.inl hpr, Or.inl hec, Or.inl hce, Or.inl hnot, hpa⟩
  | propose v p hevt hid hprop hctx =>
    refine ⟨Or.inr ⟨v, p, hprop, rfl, hevt, hid, fun d hd => ?_⟩, Or.inl rfl,
      Or.inl rfl, Or.inl rfl, rfl⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨d, hd, rfl⟩
  | echo emsg s v p hevt hdec hecho hver hev =>
    exact ⟨Or.inl rfl, Or.inr ⟨v, p, emsg, s, hecho, rfl,
      fun h => Finset.mem_union_right _ (mem_echoBuf.2 ⟨h, rfl⟩), hevt, hdec,
      hver⟩, Or.inl rfl, Or.inl rfl, rfl⟩
  | certify s j v p ts hid hprop hcert hcomb =>
    exact ⟨Or.inl rfl, Or.inl rfl, Or.inr ⟨hcert, hid,
      fun h => Finset.mem_union_right _ (mem_wakeBuf.2 ⟨h, rfl⟩)⟩, Or.inl rfl,
      rfl⟩
  | notify emsg esigs hevt hcert =>
    exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl, rfl⟩

theorem node_evolve {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (st : Network.State Node)
    (tr : Network.Transition PBAPI.Context Nonce) (i : NodeID) (m' : Node)
    (h : HonestNode (Network.nextState crypto addr (handler codec) st tr).nodes
      i m') :
    ∃ m, HonestNode st.nodes i m ∧
      (∀ x, m.proposed = some x → m'.proposed = some x) ∧
      (∀ x, m.echoed = some x → m'.echoed = some x) ∧
      (∀ x, m.cert = some x → m'.cert = some x) ∧
      (∀ j, PBImplementation.hasShare m.shares j = true →
        PBImplementation.hasShare m'.shares j = true) ∧
      m'.params = m.params := by
  by_cases hc : ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n
  · obtain ⟨dest, ctx, l, n, rfl, hn⟩ := hc
    rw [nextState_ok crypto (addr := addr) codec st dest ctx l n hn] at h
    rcases (honestNode_set hn.lt).1 h with ⟨rfl, rfl⟩ | ⟨-, hm⟩
    · have hs := step_at crypto codec st ctx
        (Network.transitionEvent crypto (.local_ i ctx l)) n
      have hsh := handler_shares codec n
        (inp crypto st ctx (Network.transitionEvent crypto (.local_ i ctx l)))
      generalize handler codec n _ = r at hs hsh ⊢
      obtain ⟨n', buf⟩ := r
      have hf := step_facts i hs
      obtain ⟨-, -, hcert, -, hpar⟩ := step_summary hs
      refine ⟨n, hn, hf.proposed, hf.echoed, ?_, ?_, hpar⟩
      · intro x hx
        rcases hcert with e | ⟨e, -⟩
        · rw [e]; exact hx
        · rw [e] at hx; cases hx
      · intro j hj
        rcases hsh with e | ⟨_, _, _, _, -, -, -, -, e, -⟩
        · simp only at e ⊢; rw [e]; exact hj
        · simp only at e ⊢; rw [e]; exact hasShare_insert _ _ _ _ hj
    · exact ⟨m', hm, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
        rfl⟩
  · rw [(nextState_frame crypto (addr := addr) codec st tr
        (not_ok_cases st tr hc)).1] at h
    exact ⟨m', h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, rfl⟩

theorem node_present {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (st : Network.State Node)
    (tr : Network.Transition PBAPI.Context Nonce) (i : NodeID) (m : Node)
    (h : HonestNode st.nodes i m) :
    ∃ m', HonestNode (Network.nextState crypto addr (handler codec) st tr).nodes
      i m' := by
  have hm := congrArg (fun l => l[i]?)
    (ProofBuilder.nextState_map_isSome crypto addr (handler codec) st tr)
  simp only [List.getElem?_map] at hm
  unfold HonestNode at h ⊢
  rw [h] at hm
  cases h' :
      (Network.nextState crypto addr (handler codec) st tr).nodes[i]? with
  | none => rw [h'] at hm; cases hm
  | some o =>
    cases o with
    | none => rw [h'] at hm; cases hm
    | some m' => exact ⟨m', rfl⟩

theorem nextState_length {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (st : Network.State Node)
    (tr : Network.Transition PBAPI.Context Nonce) :
    (Network.nextState crypto addr (handler codec) st tr).nodes.length =
      st.nodes.length := by
  have := congrArg List.length
    (ProofBuilder.nextState_map_isSome crypto addr (handler codec) st tr)
  simpa using this

theorem contextStep_ev {Nonce : Type} (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node)
    (a : AbstractPB.ExtraTransition) {i src : NodeID} {ctx : PBAPI.Context}
    {msg : ByteArray} {presigs : List (LazySignature × Nonce)}
    (hcond : AbstractPB.ContextStep rd (interp codec params st)
      { base := .local_ i ctx (.message src msg presigs), abs := a })
    {sn m : Node} {v p : ByteArray}
    (hsn : HonestNode st.nodes (interpretSender params) sn)
    (hp : sn.proposed = some (v, p)) (hm : HonestNode st.nodes i m) :
    ctx.ev v p = true := by
  simp only [AbstractPB.ContextStep] at hcond
  refine hcond ⟨absNode m, ?_⟩ ⟨absNode sn, ?_⟩ v p ?_
  · rw [interp_nodes, honestNode_map]; exact ⟨m, hm, rfl⟩
  · rw [interp_nodes, honestNode_map]; exact ⟨sn, hsn, rfl⟩
  · unfold HonestNode at hsn
    simp [interp_extra, interpretExtra, proposalOf, hsn, hp]

theorem deliver_propose {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node)
    (tr : Network.Transition PBAPI.Context Nonce)
    (a : AbstractPB.ExtraTransition) (hI : Invar crypto addr codec params st)
    (hL : LiveInvar crypto codec params st)
    (hcond : AbstractPB.ContextStep rd (interp codec params st)
      { base := tr, abs := a })
    {sn m : Node} {v p : ByteArray} {i : NodeID}
    (hsn : HonestNode st.nodes (interpretSender params) sn)
    (hp : sn.proposed = some (v, p)) (hc : sn.cert = none)
    (hm : HonestNode st.nodes i m) (he : m.echoed = none)
    (hd : Delivers tr (proposeEvent codec (interpretSender params) v p i)) :
    ∃ m', HonestNode (Network.nextState crypto addr (handler codec) st tr).nodes
      i m' ∧ m'.echoed = some (v, p) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact hd.elim
  rcases l with _ | ⟨src, msg, presigs⟩
  · exact hd.elim
  simp only [Delivers, proposeEvent] at hd
  obtain ⟨hdi, rfl, rfl, hps⟩ := hd
  subst dest
  have hev := contextStep_ev codec params st a hcond hsn hp hm
  obtain ⟨nc, rfl⟩ := presigs_single presigs _ hps
  rw [nextState_ok crypto (addr := addr) codec st i ctx _ m hm]
  refine ⟨_, (honestNode_set hm.lt).2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
  refine handler_echoes codec hinv m _ v p _
    (event_sig crypto i ctx (interpretSender params) _ _ nc) ?_ ?_ ?_ ?_
  · cases hmc : m.cert with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨c1, c2, c3⟩ := c
      obtain ⟨hpm, -⟩ := hI.cert _ m c1 c2 c3 hm hmc
      have hi := hL.proposer _ m hm (by rw [hpm]; rfl)
      subst hi
      rw [hsn.unique hm] at hc
      rw [hc] at hmc
      cases hmc
  · exact he
  · rw [nsys_inp hI hm]
    obtain ⟨hps, -⟩ := hI.params _ m hm
    show EnumeratedNetwork.nodeVerify crypto.toCryptosystem _ _ _ _ _ () = true
    rw [EnumeratedNetwork.nodeVerify_eq_true_iff, hps]
    refine ⟨by simpa [Network.honestNodes] using hsn.lt, ?_⟩
    unfold EnumeratedNetwork.verify
    simp only [decide_eq_true_eq]
    exact ⟨⟨nc, rfl⟩, fun _ => hL.signedProposal sn v p hsn hp⟩
  · exact hev

theorem deliver_echo {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node)
    (tr : Network.Transition PBAPI.Context Nonce)
    (hI : Invar crypto addr codec params st)
    (hL : LiveInvar crypto codec params st)
    {sn m : Node} {v p : ByteArray} {j : NodeID}
    (hsn : HonestNode st.nodes (interpretSender params) sn)
    (hp : sn.proposed = some (v, p)) (hc : sn.cert = none)
    (hm : HonestNode st.nodes j m) (he : m.echoed = some (v, p))
    (hs : PBImplementation.hasShare sn.shares j = false)
    (hd : Delivers tr (echoEvent codec (interpretSender params) v p j)) :
    ∃ sn',
      HonestNode (Network.nextState crypto addr (handler codec) st tr).nodes
      (interpretSender params) sn' ∧
      (sn'.cert.isSome = true ∨ PBImplementation.hasShare sn'.shares j = true)
    := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact hd.elim
  rcases l with _ | ⟨src, msg, presigs⟩
  · exact hd.elim
  simp only [Delivers, echoEvent] at hd
  obtain ⟨hdi, hsj, rfl, hps⟩ := hd
  subst dest src
  obtain ⟨nc, rfl⟩ := presigs_single presigs _ hps
  rw [nextState_ok crypto (addr := addr) codec st _ ctx _ sn hsn]
  refine ⟨_, (honestNode_set hsn.lt).2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
  have hpar := hI.params _ sn hsn
  refine handler_collects codec hinv sn _ v p _ j
    (event_share crypto (interpretSender params) ctx j _ _ nc) hc hp ?_ ?_ ?_ ?_
  · rw [hpar.2.2.2, hpar.1]
  · rw [hpar.2.2.1, ← hI.length]; exact hm.lt
  · exact hs
  · rw [nsys_inp hI hsn]
    have hj : j < (Network.honestNodes st.nodes).length := by
      simpa [Network.honestNodes] using hm.lt
    show Network.nodeVerifyShare crypto _ _ _ _ _ () = true
    simp only [Network.nodeVerifyShare, hj, ↓reduceIte]
    unfold Network.verifyShare
    simp only [decide_eq_true_eq]
    exact ⟨⟨nc, rfl⟩, fun _ => hL.shared j m v p hm he⟩

theorem deliver_wake {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (st : Network.State Node)
    (tr : Network.Transition PBAPI.Context Nonce) {sn : Node} {s : NodeID}
    (e : Network.MessageEvent) (hes : e.dest = s)
    (hsn : HonestNode st.nodes s sn) (hc : sn.cert.isSome = true)
    (hd : Delivers tr e) :
    ∃ sn',
      HonestNode (Network.nextState crypto addr (handler codec) st tr).nodes s
      sn' ∧ sn'.notified = true := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact hd.elim
  rcases l with _ | ⟨src, msg, presigs⟩
  · exact hd.elim
  obtain ⟨rfl, -⟩ := hd
  subst hes
  rw [nextState_ok crypto (addr := addr) codec st _ ctx _ sn hsn]
  refine ⟨_, (honestNode_set hsn.lt).2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
  exact handler_notified codec sn _ _ _ rfl hc

theorem delivers_local {Nonce : Type}
    {tr : Network.Transition PBAPI.Context Nonce} {e : Network.MessageEvent}
    (hd : Delivers tr e) : ∃ ctx l, tr = .local_ e.dest ctx l := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact hd.elim
  rcases l with _ | ⟨src, msg, presigs⟩
  · exact hd.elim
  exact ⟨ctx, _, by rw [hd.1]⟩

theorem lt_of_nsys_verify {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} {codec : Codec.Bytes Message}
    {params : List (Option PBAPI.Parameters)} {st : Network.State Node}
    (hI : Invar crypto addr codec params st) {dest : NodeID} {n : Node}
    (hn : HonestNode st.nodes dest n) {ctx : PBAPI.Context} {evt : Event}
    {k : NodeID} {msg sg : ByteArray}
    (h : (nsys n (inp crypto st ctx evt)).verify k msg sg () = true) :
    k < n.params.size := by
  rw [nsys_inp hI hn] at h
  have := ((EnumeratedNetwork.nodeVerify_eq_true_iff _ _ _ _ _ _).1 h).1
  rw [(hI.params dest n hn).2.2.1, ← hI.length]
  simpa [Network.honestNodes] using this

theorem verifyShare_of_nsys {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members} {codec : Codec.Bytes Message}
    {params : List (Option PBAPI.Parameters)} {st : Network.State Node}
    (hI : Invar crypto addr codec params st) {dest : NodeID} {n : Node}
    (hn : HonestNode st.nodes dest n) {ctx : PBAPI.Context} {evt : Event}
    {k : NodeID} {msg sh : ByteArray}
    (h : (nsys n (inp crypto st ctx evt)).threshold.verifyShare k msg sh () =
      true) :
    k < (Network.honestNodes st.nodes).length ∧
      Network.verifyShare crypto (Network.honestNodes st.nodes) st.sched.shared
        k msg sh () = true := by
  rw [nsys_inp hI hn] at h
  change Network.nodeVerifyShare crypto _ _ k msg sh () = true at h
  unfold Network.nodeVerifyShare at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

theorem liveInvar_congr {Nonce : Type} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes Message} {params : List (Option PBAPI.Parameters)}
    {st st' : Network.State Node} (hn : st'.nodes = st.nodes)
    (hs : st'.sched.signed = st.sched.signed)
    (hh : st'.sched.shared = st.sched.shared)
    (hp : ∀ e ∈ st.sched.pendingm, (∃ m, HonestNode st.nodes e.dest m) →
      e ∈ st'.sched.pendingm) (hL : LiveInvar crypto codec params st) :
    LiveInvar crypto codec params st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hL
  rw [← hn] at hp
  rw [← hn, ← hs, ← hh] at *
  refine ⟨h1, h2, h3, ?_, ?_, ?_, h7, h8, h9, h10, h11⟩
  · intro s v p i n hs hp' hc hn' he
    exact hp _ (h4 s v p i n hs hp' hc hn' he) ⟨n, hn'⟩
  · intro s v p j n hs hp' hc hn' he hsh
    exact hp _ (h5 s v p j n hs hp' hc hn' he hsh) ⟨s, hs⟩
  · intro s hs hc hnf
    exact hp _ (h6 s hs hc hnf) ⟨s, hs⟩

theorem liveInvar_local {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (hinv : Codec.Invertible codec)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node)
    (dest : NodeID) (ctx : PBAPI.Context) (l : Network.LocalTransition Nonce)
    (n : Node) (hn : HonestNode st.nodes dest n)
    (hI : Invar crypto addr codec params st)
    (hL : LiveInvar crypto codec params st)
    (hcond : AbstractPB.ContextStep rd (interp codec params st)
      { base := .local_ dest ctx l,
        abs := interpretTransition crypto codec params st
          (.local_ dest ctx l) })
    : LiveInvar crypto codec params
      (Network.nextState crypto addr (handler codec) st
          (.local_ dest ctx l)) := by
  have hd := hn.lt
  have hpar := hI.params dest n hn
  obtain ⟨hps, hpd, hpz, hpi⟩ := hpar
  have hdp :=
    @deliver_propose _ crypto addr codec hinv params st (.local_ dest ctx l)
    _ hI hL hcond
  have hde :=
    @deliver_echo _ crypto addr codec hinv params st (.local_ dest ctx l) hI hL
  have hdw := @deliver_wake _ crypto addr codec st (.local_ dest ctx l)
  have hkept := pending_kept crypto (addr := addr) codec st (.local_ dest ctx l)
  have heq := nextState_ok crypto (addr := addr) codec st dest ctx l n hn
  have hstep := step_at crypto codec st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l)) n
  have hsh := handler_shares codec n
    (inp crypto st ctx (Network.transitionEvent crypto (.local_ dest ctx l)))
  generalize Network.nextState crypto addr (handler codec) st
    (.local_ dest ctx l) = st' at hdp hde hdw hkept heq ⊢
  generalize handler codec n _ = r at heq hstep hsh
  obtain ⟨n', buf⟩ := r
  simp only at hsh heq
  have hnodes : st'.nodes = st.nodes.set dest (some n') := by rw [heq]
  have hsig : st'.sched.signed =
      st.sched.signed ∪ Network.sealMessages buf dest := by
    rw [heq, sched_signed]
  have hshd : st'.sched.shared =
      st.sched.shared ∪ Network.sealShares buf dest := by
    rw [heq, sched_shared]
  have htx : ∀ k < n.params.size, ∀ msg sigs,
      (⟨n.params.dir.address! k, msg, sigs⟩ : Network.Transmission) ∈ buf →
      Network.MessageEvent.mk k dest msg sigs ∈ st'.sched.pendingm := by
    intro k hk msg sigs htx
    rw [heq]
    exact mem_pending_transmit crypto addr _ _ buf dest n.params.dir hpd.symm k
      hk msg sigs htx
  have hset : ∀ i m, HonestNode st'.nodes i m ↔
      (i = dest ∧ m = n') ∨ (i ≠ dest ∧ HonestNode st.nodes i m) := by
    intro i m; rw [hnodes]; exact honestNode_set hd
  have hhon : Network.honestNodes st'.nodes = Network.honestNodes st.nodes := by
    rw [hnodes]; exact honest_set hn
  have hlen : st'.nodes.length = st.nodes.length := by
    rw [hnodes, List.length_set]
  have hf := step_facts dest hstep
  obtain ⟨hprop, hecho, hcert, hnotf, -⟩ := step_summary hstep
  have hshk : ∀ k, PBImplementation.hasShare n.shares k = true →
      PBImplementation.hasShare n'.shares k = true := by
    intro k hk
    rcases hsh with e | ⟨_, _, _, _, -, -, -, -, e, -⟩
    · rw [e]; exact hk
    · rw [e]; exact hasShare_insert _ _ _ _ hk
  have back : ∀ i m, HonestNode st'.nodes i m → ∃ m0, HonestNode st.nodes i m0 ∧
      (m.cert = none → m0.cert = none) ∧
      (∀ k, PBImplementation.hasShare m.shares k = false →
        PBImplementation.hasShare m0.shares k = false) ∧
      (m.echoed = none → m0.echoed = none) ∧
      (m.notified = false → m0.notified = false) ∧
      (∀ x, m0.proposed = some x → m.proposed = some x) := by
    intro i m hm
    rcases (hset i m).1 hm with ⟨hi, hm'⟩ | ⟨-, hm0⟩
    · subst hi hm'
      refine ⟨n, hn, ?_, ?_, ?_, ?_, hf.proposed⟩
      · intro hc
        rcases hcert with e | ⟨e, -⟩
        · rw [← e]; exact hc
        · exact e
      · intro k hk
        cases h0 : PBImplementation.hasShare n.shares k
        · rfl
        · rw [hshk k h0] at hk; cases hk
      · intro he
        cases h0 : n.echoed with
        | none => rfl
        | some x => rw [hf.echoed x h0] at he; cases he
      · intro hnf
        rcases hnotf with e | e
        · rw [← e]; exact hnf
        · rw [e] at hnf; cases hnf
    · exact ⟨m, hm0, id, fun _ h => h, id, id, fun _ h => h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro i m v p hm he
    rw [hshd, Finset.mem_union]
    rcases (hset i m).1 hm with ⟨hi, hm'⟩ | ⟨-, hm0⟩
    · subst hi hm'
      rcases hecho with e | ⟨v', p', emsg, sg, -, he', htx', -, -, hver⟩
      · rw [e] at he; exact Or.inl (hL.shared _ n v p hn he)
      · rw [he'] at he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        right
        rw [Network.mem_sealShares]
        exact ⟨rfl, _, htx' (lt_of_nsys_verify hI hn hver), by simp [echoTx]⟩
    · exact Or.inl (hL.shared i m v p hm0 he)
  ·
    intro s v p hs hp
    rcases (hset _ s).1 hs with ⟨hSd, hs'⟩ | ⟨-, hs0⟩
    · subst hs'
      have hnS : HonestNode st.nodes (interpretSender params) n := hSd ▸ hn
      rcases hprop with ep | ⟨v1, p1, hn0, -⟩
      · have hp0 : n.proposed = some (v, p) := ep ▸ hp
        have old := hL.shares n v p hnS hp0
        rcases hsh with e | ⟨j, sh, v', p', hp', hj, hsj, hv, e, -⟩
        all_goals try replace hv := (verifyShare_of_nsys hI hn hv).2
        · rw [e]
          intro k sk hk
          obtain ⟨hlt, hv⟩ := old k sk hk
          refine ⟨by rw [hlen]; exact hlt, ?_⟩
          rw [hhon, hshd]
          exact verifyShare_mono _ _ Finset.subset_union_left _ _ _ hv
        · rw [hp0] at hp'
          simp only [Option.some.injEq, Prod.mk.injEq] at hp'
          obtain ⟨rfl, rfl⟩ := hp'
          rw [e]
          intro k sk hk
          rw [Dafny.Map.get?_insert_eq] at hk
          split_ifs at hk with hkj
          · cases hk; subst hkj
            refine ⟨?_, ?_⟩
            · rw [hlen, hI.length, ← hpz]
              exact hj
            · rw [hhon, hshd]
              exact verifyShare_mono _ _ Finset.subset_union_left _ _ _ hv
          · obtain ⟨hlt, hv⟩ := old k sk hk
            refine ⟨by rw [hlen]; exact hlt, ?_⟩
            rw [hhon, hshd]
            exact verifyShare_mono _ _ Finset.subset_union_left _ _ _ hv
      · have h0 := hL.noShares n hnS hn0
        rcases hsh with e | ⟨_, _, _, _, hp', -⟩
        · rw [e, h0]; simp
        · rw [hn0] at hp'; cases hp'
    · intro k sk hk
      obtain ⟨hlt, hv⟩ := hL.shares s v p hs0 hp k sk hk
      refine ⟨by rw [hlen]; exact hlt, ?_⟩
      rw [hhon, hshd]
      exact verifyShare_mono _ _ Finset.subset_union_left _ _ _ hv
  ·
    intro s hs hc
    rcases (hset _ s).1 hs with ⟨hSd, hs'⟩ | ⟨-, hs0⟩
    · subst hs'
      have hnS : HonestNode st.nodes (interpretSender params) n := hSd ▸ hn
      obtain ⟨m0, hm0, hc0, -⟩ := back _ _ hs
      have hc0 := hc0 hc
      rw [hm0.unique hnS] at hc0
      rcases hsh with e | ⟨j, sh, v', p', hp', hj, hsj, hv, e, hcomb⟩
      all_goals try replace hv := (verifyShare_of_nsys hI hn hv).2
      · rw [e]; exact hL.combine n hnS hc0
      · rw [e, size_insert_of_contains_false _ _ _ hsj]
        have hsz : n.params.size = params.length := hpz
        by_cases hq : PBAPI.quorum params.length ≤ n.shares.size + 1
        · right
          have hnone := hcomb hc (by rw [hsz]; exact hq)
          rw [nsys_inp hI hn] at hnone
          have old := hL.shares n v' p' hnS hp'
          have := combine_none_lt crypto (Network.honestNodes st.nodes)
            st.sched.shared _ (n.shares.insert j sh) hnone ?_
          · rwa [size_insert_of_contains_false _ _ _ hsj] at this
          · intro k sk hk
            rw [Dafny.Map.get?_insert_eq] at hk
            split_ifs at hk with hkj
            · cases hk; subst hkj
              refine ⟨?_, hv⟩
              simp only [Network.honestNodes, List.length_map]
              rw [hI.length, ← hsz]; exact hj
            · obtain ⟨hlt, hv⟩ := old k sk hk
              exact ⟨by simpa [Network.honestNodes] using hlt, hv⟩
        · left; omega
    · exact hL.combine s hs0 hc
  ·
    intro s v p i m hs hp hc hm he
    obtain ⟨m0, hm0, -, -, he0, -, -⟩ := back i m hm
    have he0 := he0 he
    rcases (hset _ s).1 hs with ⟨hSd, hs'⟩ | ⟨hSd, hs0⟩
    · subst hs'
      have hnS : HonestNode st.nodes (interpretSender params) n := hSd ▸ hn
      rcases hprop with ep | ⟨v1, p1, -, hp1, -, -, hbuf⟩
      · have hp0 : n.proposed = some (v, p) := ep ▸ hp
        have hc0 : n.cert = none := by
          rcases hcert with e | ⟨e, -⟩
          · rw [← e]; exact hc
          · exact e
        by_cases hdl : Delivers (.local_ dest ctx l)
            (proposeEvent codec (interpretSender params) v p i)
        · obtain ⟨m', hm', he'⟩ := hdp hnS hp0 hc0 hm0 he0 hdl
          rw [hm'.unique hm, he] at he'
          cases he'
        · exact hkept _ (hL.proposals n v p i m0 hnS hp0 hc0 hm0 he0) hdl
      · rw [hp1] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        have hi : i < n.params.size := by rw [hpz, ← hI.length]; exact hm0.lt
        have := htx i hi _ _ (hbuf i hi)
        simpa [proposeTx, proposeEvent, hSd] using this
    · have hc0 := hc
      by_cases hdl : Delivers (.local_ dest ctx l)
          (proposeEvent codec (interpretSender params) v p i)
      · obtain ⟨m', hm', he'⟩ := hdp hs0 hp hc0 hm0 he0 hdl
        rw [hm'.unique hm, he] at he'
        cases he'
      · exact hkept _ (hL.proposals s v p i m0 hs0 hp hc0 hm0 he0) hdl
  ·
    intro s v p j m hs hp hc hm he hsj
    obtain ⟨s0, hs0, hc0, hsj0, -, -, -⟩ := back _ s hs
    have hc0 := hc0 hc
    have hsj0 := hsj0 j hsj
    rcases (hset j m).1 hm with ⟨hj, hm'⟩ | ⟨-, hm0⟩
    · subst hj hm'
      rcases hecho with e | ⟨v', p', emsg, sg, -, he', htx', -, -, hver⟩
      · have he0 : n.echoed = some (v, p) := e ▸ he
        have hp0 := hL.echoedProposal s0 _ n v p hs0 hn he0
        by_cases hdl : Delivers (.local_ j ctx l)
            (echoEvent codec (interpretSender params) v p j)
        · obtain ⟨s', hs', hor⟩ := hde hs0 hp0 hc0 hn he0 hsj0 hdl
          rw [hs'.unique hs] at hor
          rcases hor with h | h
          · rw [hc] at h; cases h
          · rw [hsj] at h; cases h
        · exact hkept _ (hL.echoes s0 v p _ n hs0 hp0 hc0 hn he0 hsj0) hdl
      · rw [he'] at he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hlt := lt_of_nsys_verify hI hn hver
        have := htx _ hlt _ _ (htx' hlt)
        simpa [echoTx, echoEvent, hps, hpi] using this
    · have hp0 := hL.echoedProposal s0 j m v p hs0 hm0 he
      by_cases hdl : Delivers (.local_ dest ctx l)
          (echoEvent codec (interpretSender params) v p j)
      · obtain ⟨s', hs', hor⟩ := hde hs0 hp0 hc0 hm0 he hsj0 hdl
        rw [hs'.unique hs] at hor
        rcases hor with h | h
        · rw [hc] at h; cases h
        · rw [hsj] at h; cases h
      · exact hkept _ (hL.echoes s0 v p j m hs0 hp0 hc0 hm0 he hsj0) hdl
  ·
    intro s hs hc hnf
    rcases (hset _ s).1 hs with ⟨hSd, hs'⟩ | ⟨hSd, hs0⟩
    · subst hs'
      have hnS : HonestNode st.nodes (interpretSender params) n := hSd ▸ hn
      rcases hcert with e | ⟨-, hid, htx'⟩
      · have hc0 : n.cert.isSome = true := e ▸ hc
        have hnf0 : n.notified = false := by
          rcases hnotf with e' | e'
          · rw [← e']; exact hnf
          · rw [e'] at hnf; cases hnf
        by_cases hdl : Delivers (.local_ dest ctx l)
            (wakeEvent codec (interpretSender params))
        · obtain ⟨s', hs', hnt⟩ := hdw _ rfl hnS hc0 hdl
          rw [hs'.unique hs, hnf] at hnt
          cases hnt
        · exact hkept _ (hL.wake n hnS hc0 hnf0) hdl
      · have hlt : n.params.sender < n.params.size := by
          rw [← hid, hpi, hpz, ← hI.length]; exact hd
        have := htx _ hlt _ _ (htx' hlt)
        simpa [wakeTx, wakeEvent, hps, hpi, hid, hSd] using this
    · have hdl : ¬ Delivers (.local_ dest ctx l)
          (wakeEvent codec (interpretSender params)) := by
        intro h
        obtain ⟨_, _, h'⟩ := delivers_local h
        simp only [Network.Transition.local_.injEq, wakeEvent] at h'
        exact hSd h'.1.symm
      exact hkept _ (hL.wake s hs0 hc hnf) hdl
  ·
    intro s v p hs hp
    rw [hsig, Finset.mem_union]
    rcases (hset _ s).1 hs with ⟨hSd, hs'⟩ | ⟨-, hs0⟩
    · subst hs'
      rcases hprop with e | ⟨v', p', -, hp', -, -, hbuf⟩
      · exact Or.inl (hL.signedProposal n v p (hSd ▸ hn) (e ▸ hp))
      · rw [hp'] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        right
        rw [Network.mem_sealMessages]
        have h0 : 0 < n.params.size := by
          rw [hpz, ← hI.length]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hd
        exact ⟨hSd, _, hbuf 0 h0, by simp [proposeTx]⟩
    · exact Or.inl (hL.signedProposal s v p hs0 hp)
  ·
    intro s j m v p hs hm he
    obtain ⟨s0, hs0, -, -, -, -, hfwd⟩ := back _ s hs
    apply hfwd
    rcases (hset j m).1 hm with ⟨hj, hm'⟩ | ⟨-, hm0⟩
    · subst hj hm'
      rcases hecho with e | ⟨v', p', emsg, sg, -, he', -, -, hdec, hver⟩
      · exact hL.echoedProposal s0 _ n v p hs0 hn (e ▸ he)
      · rw [he'] at he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hver' : Network.verify crypto (Network.honestNodes st.nodes)
            st.sched.signed (interpretSender params) emsg sg () = true := by
          rw [nsys_inp hI hn, hps] at hver
          exact ((EnumeratedNetwork.nodeVerify_eq_true_iff _ _ _ _ _ _).1
            hver).2
        unfold Network.verify EnumeratedNetwork.verify at hver'
        simp only [decide_eq_true_eq] at hver'
        have hh : (Network.honestNodes st.nodes)[interpretSender params]! =
            true := by
          have h' := hs0
          unfold HonestNode at h'
          simp [Network.honestNodes, h']
        have hmem := hver'.2 ⟨by simpa [Network.honestNodes] using hs0.lt, hh⟩
        obtain ⟨vs, ps, hps, rfl⟩ := hI.signed _ _ _ hmem hs0
        rw [dec_enc hinv] at hdec
        simp only [Option.some.injEq, PBImplementation.Message.propose.injEq]
          at hdec
        obtain ⟨rfl, rfl⟩ := hdec
        exact hps
    · exact hL.echoedProposal s0 j m v p hs0 hm0 he
  ·
    intro i m hm hp
    rcases (hset i m).1 hm with ⟨hi, hm'⟩ | ⟨-, hm0⟩
    · subst hi hm'
      rcases hprop with e | ⟨-, -, -, -, -, hid, -⟩
      · exact hL.proposer _ n hn (e ▸ hp)
      · rw [hpi, hps] at hid; exact hid
    · exact hL.proposer i m hm0 hp
  ·
    intro s hs hp
    rcases (hset _ s).1 hs with ⟨hSd, hs'⟩ | ⟨-, hs0⟩
    · subst hs'
      have hp0 : n.proposed = none := by
        cases h0 : n.proposed with
        | none => rfl
        | some x => rw [hf.proposed x h0] at hp; cases hp
      have h0 := hL.noShares n (hSd ▸ hn) hp0
      rcases hsh with e | ⟨_, _, _, _, hp', -⟩
      · rw [e, h0]
      · rw [hp0] at hp'; cases hp'
    · exact hL.noShares s hs0 hp
  ·
    rw [hhon]; exact hL.pattern

theorem liveInvar_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (hinv : Codec.Invertible codec)
    (params : List (Option PBAPI.Parameters))
    (hP : PBAPI.implParamsOk params) (st : Network.State Node)
    (tr : Network.Transition PBAPI.Context Nonce)
    (hI : Invar crypto addr codec params st)
    (hL : LiveInvar crypto codec params st)
    (hcond : AbstractPB.ContextStep rd (interp codec params st)
      { base := tr, abs := interpretTransition crypto codec params st tr }) :
    LiveInvar crypto codec params
      (Network.nextState crypto addr (handler codec) st tr) := by
  by_cases hc : ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n
  · obtain ⟨dest, ctx, l, n, rfl, hn⟩ := hc
    exact liveInvar_local crypto (addr := addr) codec hinv params st dest
      ctx l n hn hI hL hcond
  · obtain ⟨h1, h2, h3⟩ := nextState_frame crypto (addr := addr) codec st tr
      (not_ok_cases st tr hc)
    refine liveInvar_congr h1 h2 h3 ?_ hL
    rintro e he ⟨m, hm⟩
    refine pending_kept crypto (addr := addr) codec st tr e he fun hdl => ?_
    obtain ⟨ctx, l, rfl⟩ := delivers_local hdl
    exact hc ⟨_, ctx, l, m, rfl, hm⟩

theorem queryValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st)
    (hL : LiveInvar crypto codec params st)
    (id : NodeID) (evt : Event) (n : Node) (hn : st.nodes[id]! = some n)
    (input : Async.ProgramQuery.Input LazySignature)
    (hthr : input.sys.threshold.verifyThreshold =
      Network.verifyThreshold crypto (Network.honestNodes st.nodes)
        st.sched.shared) :
    AbstractPB.QueryValid crypto codec PBImplementation.Message.propose
      (interp codec params st) id evt
      (PBImplementation.interface codec n input) := by
  have hn' : HonestNode st.nodes id n := honestNode_iff_getElem!.2 hn
  unfold AbstractPB.QueryValid
  rw [interp_nodes, ifHonest_of_honestNode (honestNode_map.2 ⟨n, hn', rfl⟩)]
  simp only [PBImplementation.interface, PBImplementation.interfaceHelper,
    Async.ProgramQuery.Input.atNodes, Async.ProgramQuery.Cryptography.atNodes,
    Async.Runtime.Threshold.atNodes, hthr, absNode]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · intro v p ts hc
    rw [hc]
    exact ⟨rfl, (hI.cert _ _ _ _ _ hn' hc).2⟩
  · intro v p ts
    constructor
    · intro hv
      exact ⟨combined_of_verifyThreshold _ _ _ _ _ hv,
        certifiable_of_verifyThreshold crypto hinv params st hI v p ts hv⟩
    · rintro ⟨rfl, hc⟩
      exact verifyThreshold_of_certifiable crypto codec params st hL v p hc
  · intro v p hc
    cases hcert : n.cert with
    | none => rw [hcert] at hc; simp at hc
    | some c =>
      rw [hcert] at hc
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨c1, c2, c3⟩ := c
      simp only at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨c3, rfl⟩

theorem proposalOf_set {nodes : List (Option Node)} {dest : NodeID}
    {n n' : Node} (hn : HonestNode nodes dest n)
    (hp : n'.proposed = n.proposed) (s : NodeID) :
    proposalOf (nodes.set dest (some n')) s = proposalOf nodes s := by
  have hd := hn.lt
  unfold proposalOf
  rw [List.getElem?_set]
  by_cases h : dest = s
  · subst h
    unfold HonestNode at hn
    simp only [hd, ↓reduceIte, hn, hp]
  · simp only [h, ↓reduceIte]

theorem nextNode_other {Nonce : Type} (crypto : Cryptosystem Nonce)
    (ast : AbstractPB.State) (dest : NodeID) (ctx : PBAPI.Context)
    (l : Network.LocalTransition Nonce) (a : AbstractPB.ExtraTransition)
    (k : NodeID) (hk : k ≠ dest) (x : AbstractPB.Node) :
    AbstractPB.nextNode rd crypto ast { base := .local_ dest ctx l, abs := a }
      k x = x := by
  cases a <;> cases l <;> simp [AbstractPB.nextNode, Ne.symm hk]

theorem nextNodes_noop {Nonce : Type} (crypto : Cryptosystem Nonce)
    (ast : AbstractPB.State) (base : Network.Transition PBAPI.Context Nonce) :
    ProofBuilder.nextNodes (AbstractPB.nextNode rd crypto) ast
      { base := base, abs := .noop } = ast.nodes := by
  apply List.ext_getElem?
  intro k
  rw [AbstractPB.nextNodes_getElem?]
  cases ast.nodes[k]? with
  | none => rfl
  | some o => cases o <;> rfl

theorem interpretTransition_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (st : Network.State Node) (dest : NodeID) (ctx : PBAPI.Context)
    (l : Network.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes dest n) :
    interpretTransition crypto codec params st (.local_ dest ctx l) =
      classify n (handler codec n (inp crypto st ctx
        (Network.transitionEvent crypto (.local_ dest ctx l)))).1 := by
  unfold interpretTransition
  unfold HonestNode at hn
  simp only [hn]

theorem interpretTransition_absent {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node)
    (dest : NodeID) (ctx : PBAPI.Context) (l : Network.LocalTransition Nonce)
    (h : ¬ ∃ n, HonestNode st.nodes dest n) :
    interpretTransition crypto codec params st (.local_ dest ctx l) =
      .noop := by
  simp only [interpretTransition]
  cases hx : st.nodes[dest]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some n => exact absurd ⟨n, hx⟩ h

theorem nextExtra_frozen {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (st : Network.State Node) (hI : Invar crypto addr codec params st)
    (dest : NodeID) (ctx : PBAPI.Context)
    (l : Network.LocalTransition Nonce) (a : AbstractPB.ExtraTransition)
    (n : Node) (hn : HonestNode st.nodes dest n)
    (h : l = .interrupt → (ctx.propose ()).isSome = true →
      n.params.id = n.params.sender → n.proposed ≠ none) :
    AbstractPB.nextExtra rd (interp codec params st)
      { base := .local_ dest ctx l, abs := a } = (interp codec params st).extra
    := by
  have hpar := hI.params dest n hn
  cases l with
  | message => rfl
  | interrupt =>
    simp only [AbstractPB.nextExtra, rd, AbstractPB.contextReader]
    cases hin : ctx.propose () with
    | none => rfl
    | some vp =>
      split_ifs with hg
      · exfalso
        obtain ⟨hds, -, hpo⟩ := hg
        simp only [interp_extra, interpretExtra] at hds hpo
        have hid : n.params.id = n.params.sender := by
          rw [hpar.2.2.2, hpar.1]; exact hds
        apply h rfl (by rw [hin]; rfl) hid
        rw [← hds] at hpo
        unfold HonestNode at hn
        simp only [proposalOf, hn] at hpo
        exact hpo
      · rfl

theorem step_abstract {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st)
    (hL : LiveInvar crypto codec params st)
    (dest : NodeID) (ctx : PBAPI.Context)
    (l : Network.LocalTransition Nonce) (n n' : Node) (buf : Network.Buffer)
    (hn : HonestNode st.nodes dest n) (hs : Step codec n (inp crypto st ctx
      (Network.transitionEvent crypto (.local_ dest ctx l))) n' buf) :
    let ast := interp codec params st
    let atr : AbstractPB.Transition PBAPI.Context Nonce :=
      { base := .local_ dest ctx l, abs := classify n n' }
    proposalOf (st.nodes.set dest (some n')) (interpretSender params) =
      (AbstractPB.nextExtra rd ast atr).proposal ∧
    (AbstractPB.nextExtra rd ast atr).sender = interpretSender params ∧
    absNode n' = AbstractPB.nextNode rd crypto ast atr dest (absNode n) := by
  have hpar := hI.params dest n hn
  have hsender : ∀ a, (AbstractPB.nextExtra rd (interp codec params st)
      { base := .local_ dest ctx l, abs := a }).sender =
        interpretSender params := fun a =>
    AbstractPB.nextExtra_sender rd _ _
  cases hs with
  | idle n' hpa hpr hec hce hnot hnoprop =>
    have hcl : classify n n' = .noop := by simp [classify, hpr, hec, hce, hnot]
    have hfr := nextExtra_frozen crypto (addr := addr) codec params st hI dest
      ctx l .noop n hn
      (fun hl hin hid hpr0 => hnoprop (by rw [hl]; rfl) ⟨hid, hpr0, hin⟩)
    simp only [hcl, hfr, interp_extra, interpretExtra, AbstractPB.nextNode]
    refine ⟨proposalOf_set hn hpr _, trivial, ?_⟩
    simp [absNode, hec, hce, hnot]
  | propose v p hevt hid hprop hctx =>
    have hcl : classify n { n with proposed := some (v, p) } =
        .propose v p := by
      simp [classify, hprop]
    have hl : l = .interrupt := by
      cases l with
      | interrupt => rfl
      | message => simp [inp, Network.transitionEvent] at hevt
    subst hl
    have hds : dest = interpretSender params := by
      rw [hpar.2.2.2, hpar.1] at hid; exact hid
    have hpo : proposalOf st.nodes (interpretSender params) = none := by
      unfold HonestNode at hn
      rw [← hds]; simp only [proposalOf, hn, hprop]
    have hhs : AbstractPB.HonestSender (interp codec params st) := by
      refine ⟨absNode n, ?_⟩
      simp only [interp_nodes, interp_extra, interpretExtra]
      rw [honestNode_map, ← hds]
      exact ⟨n, hn, rfl⟩
    have hctx' : ctx.propose () = some (v, p) := hctx
    simp only [hcl, hsender, AbstractPB.nextNode]
    refine ⟨?_, trivial, rfl⟩
    simp only [AbstractPB.nextExtra, rd, AbstractPB.contextReader, hctx',
      interp_extra, interpretExtra, hhs, hpo, hds, and_self, ↓reduceIte]
    have hd := hn.lt
    rw [← hds]
    simp only [proposalOf, List.getElem?_set_self hd]
  | echo emsg s v p hevt hdec hecho hver hev =>
    have hcl : classify n { n with echoed := some (v, p) } = .echo v p := by
      simp [classify, hecho]
    obtain ⟨src, msg, presigs, rfl⟩ : ∃ src msg presigs,
        l = .message src msg presigs := by
      cases l with
      | interrupt => simp [inp, Network.transitionEvent] at hevt
      | message src msg presigs => exact ⟨src, msg, presigs, rfl⟩
    simp only [hcl, AbstractPB.nextExtra, AbstractPB.nextNode, interp_extra,
      interpretExtra]
    refine ⟨proposalOf_set (n' := { n with echoed := some (v, p) }) hn rfl _,
      trivial, ?_⟩
    split_ifs with hc'
    · rfl
    exfalso
    apply hc'
    refine ⟨trivial, hecho, hev, ?_⟩
    rintro ⟨s0, hs0⟩
    simp only [interp_nodes, interp_extra, interpretExtra] at hs0
    show proposalOf st.nodes (interpretSender params) = some (v, p)
    obtain ⟨ns, hns, -⟩ := honestNode_map.1 hs0
    have hlt := hns.lt
    rw [nsys_inp hI hn, hpar.1] at hver
    replace hver := ((EnumeratedNetwork.nodeVerify_eq_true_iff _ _ _ _ _ _).1
      hver).2
    simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
    have hh : (Network.honestNodes st.nodes)[interpretSender params]! =
        true := by
      unfold HonestNode at hns
      simp [Network.honestNodes, hns]
    have hmem := hver.2 ⟨by simpa [Network.honestNodes] using hlt, hh⟩
    obtain ⟨vs, ps, hps, rfl⟩ := hI.signed _ _ _ hmem hns
    rw [dec_enc hinv] at hdec
    simp only [Option.some.injEq, PBImplementation.Message.propose.injEq]
      at hdec
    obtain ⟨rfl, rfl⟩ := hdec
    unfold HonestNode at hns
    simp only [proposalOf, hns, hps]
  | certify s j v p ts hid hprop hcert hcomb =>
    have hcl : classify n
        { n with shares := n.shares.insert j s, cert := some (v, p, ts) } =
        .certify v p := by
      simp [classify, hcert]
    have hcf := certifiable_of_verifyThreshold crypto hinv params st hI v p ts
      (Network.combineKey_verifyThreshold _ _ _ _ _ _ hcomb)
    have hfr :=
      nextExtra_frozen crypto (addr := addr) codec params st hI dest ctx
        l (.certify v p)
      n hn (fun _ _ _ => by rw [hprop]; exact Option.some_ne_none _)
    simp only [hcl, hfr, AbstractPB.nextNode, interp_extra, interpretExtra]
    refine ⟨proposalOf_set
      (n' := { n with shares := n.shares.insert j s, cert := some (v, p, ts) })
      hn rfl _, trivial, ?_⟩
    split_ifs with hc'
    · simp [absNode]
    · exfalso
      apply hc'
      refine ⟨trivial, by simp [absNode, hcert], hcf, fun _ => ?_⟩
      have hds : dest = interpretSender params :=
        hL.proposer dest n hn (by rw [hprop]; rfl)
      show proposalOf st.nodes (interpretSender params) = some (v, p)
      rw [← hds]
      unfold HonestNode at hn
      simp only [proposalOf, hn, hprop]
  | notify emsg esigs hevt hcert =>
    obtain ⟨src, msg, presigs, rfl⟩ : ∃ src msg presigs,
        l = .message src msg presigs := by
      cases l with
      | interrupt => simp [inp, Network.transitionEvent] at hevt
      | message src msg presigs => exact ⟨src, msg, presigs, rfl⟩
    have hfr :=
      nextExtra_frozen crypto (addr := addr) codec params st hI dest ctx
      (.message src msg presigs) (classify n { n with notified := true }) n hn
      (fun h => nomatch h)
    simp only [hfr]
    refine ⟨proposalOf_set (n' := { n with notified := true }) hn rfl _,
      rfl, ?_⟩
    cases hnt : n.notified with
    | true =>
      have hcl : classify n { n with notified := true } = .noop := by
        simp [classify, hnt]
      simp only [hcl, AbstractPB.nextNode]
      simp [absNode, hnt]
    | false =>
      have hcl : classify n { n with notified := true } = .notify := by
        simp [classify, hnt]
      simp only [hcl, AbstractPB.nextNode]
      simp [absNode, hcert]

theorem interp_congr (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) {st st' : Network.State Node}
    (h : st'.nodes = st.nodes) :
    interp codec params st' = interp codec params st := by
  simp only [interp, ProofBuilder.interpretStateExtra, interpretNodes_eq,
    interpretExtra, h]

theorem extraState_eq {e : AbstractPB.ExtraState} {s : NodeID}
    {p : Option (ByteArray × ByteArray)} (h1 : e.sender = s)
    (h2 : e.proposal = p) : { sender := s, proposal := p } = e := by
  cases e
  simp_all

theorem nextNodes {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node)
    (tr : Network.Transition PBAPI.Context Nonce)
    (hI : Invar crypto addr codec params st)
    (hL : LiveInvar crypto codec params st) :
    let ast := interp codec params st
    let atr : AbstractPB.Transition PBAPI.Context Nonce :=
      { base := tr, abs := interpretTransition crypto codec params st tr }
    let ast' := interp codec params
      (Network.nextState crypto addr (handler codec) st tr)
    ast'.extra = (AbstractPB.next rd crypto ast atr).extra ∧
    ast'.nodes = (AbstractPB.next rd crypto ast atr).nodes := by
  intro ast atr ast'
  by_cases hc : ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n
  · obtain ⟨dest, ctx, l, n, rfl, hn⟩ := hc
    have hd := hn.lt
    simp only [ast', atr, ast, interpretTransition_ok crypto codec params st
      dest ctx l n hn, AbstractPB.next, ProofBuilder.next]
    rw [nextState_ok crypto (addr := addr) codec st dest ctx l n hn]
    have hs := step_at crypto codec st ctx
      (Network.transitionEvent crypto (.local_ dest ctx l)) n
    generalize handler codec n _ = r at hs ⊢
    obtain ⟨n', buf⟩ := r
    obtain ⟨h1, h2, h3⟩ :=
      step_abstract crypto (addr := addr) hinv params st hI hL dest ctx
        l n n' buf hn hs
    refine ⟨extraState_eq h2 h1.symm, ?_⟩
    apply List.ext_getElem?
    intro k
    rw [interp_nodes, AbstractPB.nextNodes_getElem?, interp_nodes]
    simp only [List.getElem?_map, List.getElem?_set]
    by_cases hk : dest = k
    · subst hk
      unfold HonestNode at hn
      simp only [hd, ↓reduceIte, hn, Option.map_some, h3]
    · simp only [hk, ↓reduceIte]
      cases st.nodes[k]? with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some m =>
          simp only [Option.map_some,
            nextNode_other crypto _ dest ctx l _ k (Ne.symm hk)]
  · obtain ⟨h1, -, -⟩ := nextState_frame crypto (addr := addr) codec st tr
      (not_ok_cases st tr hc)
    have hast : ast' = ast := interp_congr codec params h1
    rw [hast]
    rcases tr with g | ⟨dest, ctx, l⟩
    · cases g; exact ⟨rfl, rfl⟩
    · have habs : ¬ ∃ n, HonestNode st.nodes dest n := fun ⟨n, hn⟩ =>
        hc ⟨dest, ctx, l, n, rfl, hn⟩
      have hfr : AbstractPB.nextExtra rd ast
          { base := .local_ dest ctx l, abs := .noop } = ast.extra := by
        cases l with
        | message => rfl
        | interrupt =>
          simp only [AbstractPB.nextExtra, rd, AbstractPB.contextReader]
          cases ctx.propose () with
          | none => rfl
          | some vp =>
            split_ifs with hg
            · exfalso
              obtain ⟨hds, ⟨s0, hs0⟩, -⟩ := hg
              simp only [ast, interp_nodes, interp_extra, interpretExtra]
                at hds hs0
              rw [honestNode_map] at hs0
              obtain ⟨m, hm, -⟩ := hs0
              rw [← hds] at hm
              exact habs ⟨m, hm⟩
            · rfl
      simp only [atr, interpretTransition_absent crypto codec params st dest
        ctx l habs, AbstractPB.next, ProofBuilder.next, nextNodes_noop, hfr]
      exact ⟨trivial, trivial⟩

theorem initNodes_eq (params : List (Option PBAPI.Parameters)) :
    Network.initNodes PBImplementation.init params =
      params.map (Option.map PBImplementation.init) := by
  apply List.ext_getElem
  · simp [Network.initNodes]
  · intro i h1 h2
    simp only [Network.initNodes, Dafny.Seq.getElem_gen, List.getElem_map,
      Fin.getElem_fin]
    split <;> simp_all

theorem init_honest (params : List (Option PBAPI.Parameters))
    (st : Network.State Node)
    (hinit : Network.Init PBImplementation.init params st) (i : NodeID)
    (n : Node) (hn : HonestNode st.nodes i n) :
    ∃ p, HonestNode params i p ∧ n = PBImplementation.init p := by
  obtain ⟨-, hnodes⟩ := hinit
  rw [initNodes_eq] at hnodes
  rw [hnodes, honestNode_map] at hn
  obtain ⟨p, hp, rfl⟩ := hn
  exact ⟨p, hp, rfl⟩

theorem init_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (h : _root_.ProofBuilder.Params.Agree PBAPI.Parameters.sender params)
    (hI : PBAPI.implParamsOkAt (crypto.directory addr) params)
    (st : Network.State Node)
    (hinit : Network.Init PBImplementation.init params st) :
    Invar crypto addr codec params st ∧
      ProofBuilder.PublicInit (S := AbstractPB.sig PBAPI.Context
        AbstractPB.PrivateCall Message) params AbstractPB.Init
        (interp codec params st) := by
  have hhon := init_honest params st hinit
  obtain ⟨⟨hsg, hsh, -⟩, hnodes⟩ := hinit
  rw [initNodes_eq] at hnodes
  have hsg' : st.sched.signed = ∅ := Finset.card_eq_zero.1 hsg
  have hsh' : st.sched.shared = ∅ := Finset.card_eq_zero.1 hsh
  have hpar : ∀ i p, HonestNode params i p →
      p.sender = interpretSender params ∧ p.dir.dir = crypto.directory addr ∧
        p.size = params.length ∧ p.id = i := by
    intro i p hp
    obtain ⟨hs, hid⟩ := hI.1.1 i p hp
    exact ⟨interpretSender_ok params h i p hp, hI.2 i p hp, hs, hid⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hnodes, List.length_map]
  · intro i n hn
    obtain ⟨p, hp, rfl⟩ := hhon i n hn
    exact hpar i p hp
  · intro i m n he; rw [hsg'] at he; simp at he
  · intro i m n he; rw [hsh'] at he; simp at he
  · intro i n v p ts hn hc
    obtain ⟨q, -, rfl⟩ := hhon i n hn
    simp [PBImplementation.init] at hc
  · intro i p hp
    exact interpretSender_ok params h i p hp
  · intro id node hnode
    rw [interp_nodes, honestNode_map] at hnode
    obtain ⟨n, hn, rfl⟩ := hnode
    obtain ⟨q, -, rfl⟩ := hhon id n hn
    rfl
  · show proposalOf st.nodes (interpretSender params) = none
    unfold proposalOf
    split
    · rename_i n hx
      obtain ⟨q, -, rfl⟩ := hhon _ n hx
      rfl
    · rfl

theorem liveInvar_init {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (st : Network.State Node)
    (hinit : Network.Init PBImplementation.init params st) :
    LiveInvar crypto codec params st := by
  have hhon := init_honest params st hinit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i n v p hn he
    obtain ⟨q, -, rfl⟩ := hhon i n hn
    simp [PBImplementation.init] at he
  · intro s v p hs hp
    obtain ⟨q, -, rfl⟩ := hhon _ s hs
    simp [PBImplementation.init] at hp
  · intro s hs hc
    obtain ⟨q, hq, rfl⟩ := hhon _ s hs
    left
    have hl := HonestNode.lt hq
    simp only [PBImplementation.init, size_empty]
    unfold PBAPI.quorum PBAPI.faults
    omega
  · intro s v p i n hs hp
    obtain ⟨q, -, rfl⟩ := hhon _ s hs
    simp [PBImplementation.init] at hp
  · intro s v p j n hs hp
    obtain ⟨q, -, rfl⟩ := hhon _ s hs
    simp [PBImplementation.init] at hp
  · intro s hs hc
    obtain ⟨q, -, rfl⟩ := hhon _ s hs
    simp [PBImplementation.init] at hc
  · intro s v p hs hp
    obtain ⟨q, -, rfl⟩ := hhon _ s hs
    simp [PBImplementation.init] at hp
  · intro s j n v p _ hn he
    obtain ⟨q, -, rfl⟩ := hhon j n hn
    simp [PBImplementation.init] at he
  · intro i n hn hp
    obtain ⟨q, -, rfl⟩ := hhon i n hn
    simp [PBImplementation.init] at hp
  · intro s hs _
    obtain ⟨q, -, rfl⟩ := hhon _ s hs
    rfl
  · obtain ⟨-, hnodes⟩ := hinit
    rw [hnodes, initNodes_eq]
    simp only [Network.honestNodes, List.map_map]
    congr 1
    funext o
    cases o <;> rfl

theorem honest_card (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node) :
    (AbstractPB.honest (interp codec params st)).card =
      (Network.honestNodes st.nodes).count true := by
  rw [Network.honestNodes, count_eq_card]
  unfold AbstractPB.honest
  rw [interp_nodes, List.length_map]
  congr 1
  apply Finset.filter_congr
  intro i _
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨m, hm, -⟩ := honestNode_map.1 hu
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨absNode m, honestNode_map.2 ⟨m, hm, rfl⟩⟩

theorem quorum_le_honest (codec : Codec.Bytes Message)
    (params : List (Option PBAPI.Parameters)) (hP : PBAPI.implParamsOk params)
    (st : Network.State Node) {Nonce : Type} {crypto : Cryptosystem Nonce}
    (hL : LiveInvar crypto codec params st) : PBAPI.quorum params.length ≤
      (AbstractPB.honest (interp codec params st)).card := by
  rw [honest_card, hL.pattern]
  have hc := Partition.count_spec (params.map Option.isSome)
  rw [List.length_map] at hc
  exact (PBAPI.quorum_le_of_supermajority params.length _ hc hP.2).1

theorem measure_fst_le {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (st : Network.State Node) :
    (measure_ crypto codec params .certifyF st).1.1 ≤ (notEchoed st).length
    := by
  simp only [measure_]
  repeat' split
  all_goals simp_all

theorem measure_notEchoed {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (st : Network.State Node) {sn : Node} {v p : ByteArray} {i : NodeID}
    {rest : List NodeID} (hsn : HonestNode st.nodes (interpretSender params) sn)
    (hp : sn.proposed = some (v, p)) (h : notEchoed st = i :: rest) :
    measure_ crypto codec params .certifyF st = (((i :: rest).length, 0),
        .messageF (proposeEvent codec (interpretSender params) v p i)) := by
  unfold HonestNode at hsn
  simp only [measure_, hsn, hp, h]

theorem measure_uncollected {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (st : Network.State Node) {sn : Node} {v p : ByteArray} {j : NodeID}
    {rest : List NodeID} (hsn : HonestNode st.nodes (interpretSender params) sn)
    (hp : sn.proposed = some (v, p)) (h : notEchoed st = [])
    (h2 : uncollected st sn = j :: rest) :
    measure_ crypto codec params .certifyF st = ((0, (j :: rest).length),
        .messageF (echoEvent codec (interpretSender params) v p j)) := by
  unfold HonestNode at hsn
  simp only [measure_, hsn, hp, h, h2]

theorem measure_snd_le {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (st : Network.State Node) {sn : Node} {v p : ByteArray}
    (hsn : HonestNode st.nodes (interpretSender params) sn)
    (hp : sn.proposed = some (v, p)) (h : notEchoed st = []) :
    (measure_ crypto codec params .certifyF st).1.1 = 0 ∧
      (measure_ crypto codec params .certifyF st).1.2 ≤
        (uncollected st sn).length := by
  unfold HonestNode at hsn
  simp only [measure_, hsn, hp, h]
  split <;> simp_all

theorem act_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option PBAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st)
    (hL : LiveInvar crypto codec params st)
    (dest : NodeID) (ctx : PBAPI.Context)
    (l : Network.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes dest n) :
    ∃ n', HonestNode (Network.nextState crypto addr (handler codec) st
        (.local_ dest ctx l)).nodes dest n' ∧
      AbstractPB.nextNode rd crypto (interp codec params st)
        { base := .local_ dest ctx l,
          abs := interpretTransition crypto codec params st
            (.local_ dest ctx l) } dest (absNode n) = absNode n' := by
  rw [interpretTransition_ok crypto codec params st dest ctx l n hn,
    nextState_ok crypto (addr := addr) codec st dest ctx l n hn]
  refine ⟨_, (honestNode_set hn.lt).2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
  have hs := step_at crypto codec st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l)) n
  exact (step_abstract crypto (addr := addr) hinv params st hI hL
    dest ctx l n _ _ hn hs).2.2.symm

theorem task {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (h : _root_.ProofBuilder.Params.Agree PBAPI.Parameters.sender params)
    (hP : PBAPI.implParamsOk params) (hinv : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTask crypto addr codec params Orders.NatNat
      interpretExtra interpretNode interpretTransition measure_
      (fun codec params st =>
        Invar crypto addr codec params st ∧ LiveInvar crypto codec params st)
      (ProofBuilder.networkProgram PBImplementation.leaf)
      (AbstractPB.Fair rd crypto)
      (ProofBuilder.ContextStepAt (AbstractPB.contextStep rd) crypto codec
        (privateCall crypto)) := by
  intro atask st tr
  simp only [ProofBuilder.ReducedConditionsTaskAt, handler_eq]
  rintro ⟨⟨hI, hL⟩, hcond⟩
  have hcond : AbstractPB.ContextStep rd (interp codec params st)
      { base := tr, abs := interpretTransition crypto codec params st tr } :=
    hcond
  have hsend : (interp codec params st).extra.sender = interpretSender params :=
    rfl
  cases atask with
  | notifyF =>
    simp only [measure_]
    by_cases hen : AbstractPB.NotifyEnabled (interp codec params st)
    · obtain ⟨s, hs, hc, hnf⟩ := hen
      rw [hsend, interp_nodes, honestNode_map] at hs
      obtain ⟨sn, hsn, rfl⟩ := hs
      have hc' : sn.cert.isSome = true := by simpa [absNode] using hc
      have hnf' : sn.notified = false := hnf
      by_cases hdl : Delivers tr (wakeEvent codec (interpretSender params))
      · left
        intro _
        obtain ⟨ctx, l, htr⟩ := delivers_local hdl
        simp only [wakeEvent] at htr
        subst htr
        obtain ⟨n', hn', hact⟩ :=
            act_step crypto (addr := addr) hinv params st hI hL _ ctx l sn hsn
        obtain ⟨sn', hsn', hnt⟩ :=
            deliver_wake crypto (addr := addr) codec st _ _ rfl hsn hc' hdl
        refine ⟨absNode sn, ?_, ?_⟩
        · rw [hsend, interp_nodes, honestNode_map]; exact ⟨sn, hsn, rfl⟩
        · show (AbstractPB.nextNode rd crypto _ _ (interpretSender params)
            (absNode sn)).notified = true
          rw [hact, hn'.unique hsn']
          exact hnt
      · right; right
        refine ⟨?_, trivial, trivial⟩
        rw [fair_iff]
        intro h
        exact hdl (h (hL.wake sn hsn hc' hnf'))
    · left
      intro h
      exact absurd h hen
  | certifyF =>
    by_cases hen : AbstractPB.CertifyEnabled crypto (interp codec params st)
    swap
    · left; intro h; exact absurd h hen
    obtain ⟨hth, hprop, s, hs, hc⟩ := hen
    rw [hsend, interp_nodes, honestNode_map] at hs
    obtain ⟨sn, hsn, rfl⟩ := hs
    have hc' : sn.cert = none := by simpa [absNode] using hc
    obtain ⟨⟨v, p⟩, hp⟩ : ∃ vp, sn.proposed = some vp := by
      have h' := hsn
      unfold HonestNode at h'
      simp only [interp_extra, interpretExtra, proposalOf, h'] at hprop
      exact Option.isSome_iff_exists.1 hprop
    have hlen := nextState_length crypto (addr := addr) codec st tr
    obtain ⟨sn', hsn'⟩ :=
        node_present crypto (addr := addr) codec st tr _ sn hsn
    obtain ⟨sn0, hsn0, hpf, -, -, hshf, -⟩ :=
      node_evolve crypto (addr := addr) codec st tr _ sn' hsn'
    rw [hsn0.unique hsn] at hpf hshf
    have hp' := hpf _ hp
    have hshE := notEchoed_shrink (st := st)
      (st' := Network.nextState crypto addr (handler codec) st tr) hlen
      (fun i n' hn' he => by
        obtain ⟨m, hm, -, hech, -⟩ :=
            node_evolve crypto (addr := addr) codec st tr i n' hn'
        refine ⟨m, hm, ?_⟩
        cases h0 : m.echoed with
        | none => rfl
        | some x => rw [hech x h0] at he; cases he)
    have hNE : ∀ i m, HonestNode st.nodes i m → m.echoed = none →
        i ∈ notEchoed st := fun i m hm he => (mem_notEchoed st i).2 ⟨m, hm, he⟩
    generalize hM : measure_ crypto codec params .certifyF
      (Network.nextState crypto addr (handler codec) st tr) = M
    obtain ⟨⟨a, b⟩, c⟩ := M
    rcases hne : notEchoed st with _ | ⟨i, rest⟩
    ·
      have hne' :
          notEchoed (Network.nextState crypto addr (handler codec) st tr) =
          [] := by
        rcases hshE with e | e
        · rw [e, hne]
        · rw [hne] at e; simp at e
      have hechoed : ∀ k m, HonestNode st.nodes k m → m.echoed.isSome = true :=
        by
        intro k m hm
        cases h0 : m.echoed with
        | some _ => rfl
        | none =>
          have := hNE k m hm h0
          rw [hne] at this
          cases this
      rcases hnu : uncollected st sn with _ | ⟨j, rest⟩
      ·
        exfalso
        have hsub : AbstractPB.honest (interp codec params st) ⊆
            sn.shares.keys := by
          intro k hk
          simp only [AbstractPB.honest, Finset.mem_filter, Finset.mem_range,
            interp_nodes] at hk
          obtain ⟨-, u, hu⟩ := hk
          obtain ⟨m, hm, -⟩ := honestNode_map.1 hu
          rw [Dafny.Map.mem_keys]
          by_contra hk
          have hsk : PBImplementation.hasShare sn.shares k = false :=
            (hasShare_false_iff _ _).2 hk
          have := (mem_uncollected st sn k).2 ⟨m, hm, hechoed k m hm, hsk⟩
          rw [hnu] at this
          cases this
        have hcard := Finset.card_le_card hsub
        rw [← Dafny.Map.size_eq_card_keys] at hcard
        have hq := quorum_le_honest codec params hP st hL
        rcases hL.combine sn hsn hc' with h | h <;> omega
      ·
        have hmu := measure_uncollected crypto codec params st hsn hp hne hnu
        rw [hmu]
        simp only
        obtain ⟨mj, hmj, hej, hsj⟩ :=
          (mem_uncollected st sn j).1 (by rw [hnu]; exact List.mem_cons_self)
        obtain ⟨⟨vj, pj⟩, hej'⟩ := Option.isSome_iff_exists.1 hej
        have hpj := hL.echoedProposal sn j mj vj pj hsn hmj hej'
        rw [hp] at hpj
        simp only [Option.some.injEq, Prod.mk.injEq] at hpj
        obtain ⟨rfl, rfl⟩ := hpj
        have hshU := uncollected_shrink (st := st) (s := sn) (s' := sn')
          (st' := Network.nextState crypto addr (handler codec) st tr) hlen
          (fun k n' hn' he hs => by
            obtain ⟨m, hm, -, -, -, -, -⟩ :=
              node_evolve crypto (addr := addr) codec st tr k n' hn'
            refine ⟨m, hm, hechoed k m hm, ?_⟩
            cases h0 : PBImplementation.hasShare sn.shares k with
            | false => rfl
            | true => rw [hshf k h0] at hs; cases hs)
        have hless :
            uncollected (Network.nextState crypto addr (handler codec) st
            tr) sn' ≠ j :: rest →
            Orders.NatNat (a, b) (0, (j :: rest).length) := by
          intro hneq
          rcases hshU with e | e
          · rw [hnu] at e; exact absurd e hneq
          · obtain ⟨h1, h2⟩ :=
                measure_snd_le crypto codec params _ hsn' hp' hne'
            rw [hM] at h1 h2
            simp only at h1 h2
            rw [hnu] at e
            right
            exact ⟨h1, by omega⟩
        by_cases hdl :
            Delivers tr (echoEvent codec (interpretSender params) v p j)
        · obtain ⟨s2, hs2, hor⟩ :=
            deliver_echo crypto (addr := addr) hinv params st tr hI hL
            hsn hp hc' hmj hej' hsj hdl
          rw [hs2.unique hsn'] at hor
          rcases hor with h | h
          · left
            intro _
            obtain ⟨ctx, l, htr⟩ := delivers_local hdl
            simp only [echoEvent] at htr
            subst htr
            obtain ⟨n', hn', hact⟩ :=
              act_step crypto (addr := addr) hinv params st hI hL _ ctx l sn hsn
            refine ⟨absNode sn, ?_, ?_⟩
            · rw [hsend, interp_nodes, honestNode_map]; exact ⟨sn, hsn, rfl⟩
            · show (AbstractPB.nextNode rd crypto _ _ (interpretSender params)
                (absNode sn)).cert.isSome = true
              rw [hact, hn'.unique hsn']
              simpa [absNode] using h
          · right; left
            apply hless
            intro e
            have := (mem_uncollected _ sn' j).1 (by rw [e]; exact
              List.mem_cons_self)
            obtain ⟨-, -, -, h'⟩ := this
            rw [h] at h'
            cases h'
        · rcases hshU with e | e
          · rw [hnu] at e
            rw [measure_uncollected crypto codec params _ hsn' hp' hne' e] at hM
            simp only [Prod.mk.injEq] at hM
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hM
            right; right
            refine ⟨?_, rfl, rfl⟩
            rw [fair_iff]
            intro h
            exact hdl (h (hL.echoes sn v p j mj hsn hp hc' hmj hej' hsj))
          · right; left
            apply hless
            intro e'
            rw [e', hnu] at e
            exact lt_irrefl _ e
    ·
      have hmu := measure_notEchoed crypto codec params st hsn hp hne
      rw [hmu]
      simp only
      obtain ⟨mi, hmi, hei⟩ :=
        (mem_notEchoed st i).1 (by rw [hne]; exact List.mem_cons_self)
      have hless :
          notEchoed (Network.nextState crypto addr (handler codec) st tr) ≠
          i :: rest → Orders.NatNat (a, b) ((i :: rest).length, 0) := by
        intro hneq
        rcases hshE with e | e
        · rw [hne] at e; exact absurd e hneq
        · have h1 := measure_fst_le crypto codec params
            (Network.nextState crypto addr (handler codec) st tr)
          rw [hM] at h1
          simp only at h1
          rw [hne] at e
          left
          show a < (i :: rest).length
          omega
      by_cases hdl : Delivers tr
          (proposeEvent codec (interpretSender params) v p i)
      · obtain ⟨m', hm', he'⟩ :=
          deliver_propose crypto (addr := addr) hinv params st tr _ hI
          hL hcond hsn hp hc' hmi hei hdl
        right; left
        apply hless
        intro e
        obtain ⟨m2, hm2, he2⟩ := (mem_notEchoed _ i).1 (by rw [e]; exact
          List.mem_cons_self)
        rw [hm2.unique hm', he'] at he2
        cases he2
      · rcases hshE with e | e
        · rw [hne] at e
          rw [measure_notEchoed crypto codec params _ hsn' hp' e] at hM
          simp only [Prod.mk.injEq] at hM
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hM
          right; right
          refine ⟨?_, rfl, rfl⟩
          rw [fair_iff]
          intro h
          exact hdl (h (hL.proposals sn v p i mi hsn hp hc' hmi hei))
        · right; left
          apply hless
          intro e'
          rw [e', hne] at e
          exact lt_irrefl _ e

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option PBAPI.Parameters))
    (h : _root_.ProofBuilder.Params.Agree PBAPI.Parameters.sender params)
    (hI : PBAPI.implParamsOkAt (crypto.directory addr) params)
    (hinv : Codec.Invertible codec) :
    ProofBuilder.ReducedConditions crypto addr codec params
      (refinement crypto addr)
      (ProofBuilder.networkProgram PBImplementation.leaf)
      PBImplementation.interface
      (AbstractPB.spec rd PBImplementation.Message.propose) (privateCall crypto)
      (AbstractPB.contextStep rd) := by
  refine ⟨Orders.natNat_spec, ProofBuilder.relation_eq,
      ProofBuilder.queryValidCompatible_eq _,
      programHandleValid crypto codec hinv, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro st hinit
    obtain ⟨hinv', hpub⟩ :=
        init_ok crypto (addr := addr) codec params h hI st hinit
    exact ⟨⟨hinv', liveInvar_init crypto codec params st hinit⟩, hpub⟩
  ·
    intro st id evt hc
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hc.2.2
    simp only [hn, Option.get_some]
    exact queryValid crypto hinv params st
      (init_ok crypto (addr := addr) codec params h hI st hc.1).1
      (liveInvar_init crypto codec params st hc.1) id evt n hn _ rfl
  ·
    rintro st tr ⟨⟨hinvar, hlive⟩, hcond⟩
    refine ⟨⟨invar_next crypto (addr := addr) codec params st tr hinvar,
      liveInvar_next crypto (addr := addr) codec hinv params hI.1 st tr hinvar
        hlive hcond⟩, ?_⟩
    exact nextNodes crypto (addr := addr) hinv params st tr hinvar hlive
  ·
    intro st tr id evt hc _
    have hI' := invar_next crypto (addr := addr) codec params st tr hc.1.1
    have hL' := liveInvar_next crypto (addr := addr) codec hinv params hI.1 st
      tr hc.1.1 hc.1.2 hc.2.2.2
    have hm :=
        ProofBuilder.nextState_map_isSome crypto addr (handler codec) st tr
    have hl' : id < (Network.nextState crypto addr (handler codec) st
        tr).nodes.length := by
      rw [← List.length_map (f := Option.isSome), hm, List.length_map]
      exact hc.2.1
    have hs' : (Network.nextState crypto addr (handler codec) st
        tr).nodes[id]!.isSome = true := by
      have := congrArg (fun l => l[id]!) hm
      rw [getElem!_pos _ id (by simpa using hl'), getElem!_pos _ id
        (by simpa using hc.2.1), List.getElem_map, List.getElem_map] at this
      rw [getElem!_pos _ id hl', this, ← getElem!_pos st.nodes id hc.2.1]
      exact hc.2.2.1
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
    simp only [handler_eq, hn']
    refine queryValid crypto hinv params _ hI' hL' id evt n' hn' _ ?_
    show Network.verifyThreshold crypto (Network.honestNodes st.nodes) _ =
      Network.verifyThreshold crypto (Network.honestNodes _) _
    rw [Network.honestNodes, Network.honestNodes, hm]
  ·
    exact task crypto (addr := addr) codec params h hI.1 hinv

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf PBImplementation.Node Nonce (Nat × Nat)
      (AbstractPB.sig PBAPI.Context AbstractPB.PrivateCall
        PBImplementation.Message) :=
  { prog := PBImplementation.leaf,
    spec := AbstractPB.proofSpec rd PBImplementation.Message.propose,
    priv := privateCall,
    rte := refinement,
    ImplParamsOk := PBAPI.implParamsOkAt,
    ContextStep := AbstractPB.contextStep rd }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨PBImplementation.codec_invertible, ?_, ?_⟩
  ·
    intro params node hemp
    simpa [proof, ProofBuilder.networkProgram, PBImplementation.leaf,
      PBImplementation.empty] using hemp
  · intro crypto addr codec params hI hok
    exact reachable crypto (addr := addr) codec params hok.1 hI hok.2

end Async.PBRemoveNetwork
