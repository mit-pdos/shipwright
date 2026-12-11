import Lib4.Pbft3.ParamsQuorum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.ClientValueCodec
import Lib4.Pbft3.FrontendAPI
import Mathlib.Data.Erased

open Runtime (NodeID Time Event Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof)

namespace FrontendImplementation

noncomputable instance instDecidableEqErased {α : Type} :
    DecidableEq (Erased α) :=
  Classical.decEq _

instance instReprErased {α : Type} : Repr (Erased α) := ⟨fun _ _ => "<ghost>"⟩

def implParamsOk (params : List (Option FrontendAPI.Parameters)) : Prop :=
  ProofBuilder.Params.Identities FrontendAPI.Parameters.size
      FrontendAPI.Parameters.id params

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option FrontendAPI.Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt FrontendAPI.Parameters.dir dir params

abbrev Key := FrontendAPI.Key

abbrev Counter := FrontendAPI.Counter

structure OwnRequests where
  issuedG : Erased (Dafny.Map Counter Runtime.Message)
  live : Dafny.Map Counter Runtime.Message
  low : Counter
  liveOk : ∀ c : Counter,
    live.get? c = if low ≤ c then issuedG.out.get? c else none

namespace OwnRequests

noncomputable instance : DecidableEq OwnRequests := Classical.decEq _

def empty : OwnRequests :=
  { issuedG := Erased.mk Dafny.Map.empty, live := Dafny.Map.empty, low := 0,
    liveOk := fun c => by simp [Dafny.Map.empty] }

@[simp] theorem empty_issuedG : empty.issuedG.out = Dafny.Map.empty :=
  Erased.out_mk _

@[simp] theorem empty_live : empty.live = Dafny.Map.empty := rfl

@[simp] theorem empty_low : empty.low = 0 := rfl

def issue (o : OwnRequests) (c : Counter) (pay : Runtime.Message) :
    OwnRequests :=
  { issuedG := Erased.mk (o.issuedG.out.insert c pay),
    live := if o.low ≤ c then o.live.insert c pay else o.live,
    low := o.low,
    liveOk := fun c' => by
      simp only [Erased.out_mk, Dafny.Map.get?_insert_eq]
      by_cases hl : o.low ≤ c
      · simp only [hl, ↓reduceIte, Dafny.Map.get?_insert_eq, o.liveOk c']
        by_cases hc : c' = c
        · simp [hc, hl]
        · simp [hc]
      · simp only [hl, ↓reduceIte, o.liveOk c']
        by_cases hc : c' = c
        · subst hc; simp [hl]
        · simp [hc] }

theorem eq_empty (o : OwnRequests) (h : o.issuedG.out = Dafny.Map.empty)
    (hl : o.low = 0) : o = empty := by
  rcases o with ⟨g, l, lo, ok⟩
  simp only at h hl
  subst hl
  have hg : g = Erased.mk Dafny.Map.empty :=
    Erased.out_inj (by rw [h, Erased.out_mk])
  subst hg
  have hl : l = Dafny.Map.empty := by
    apply Dafny.Map.ext
    intro c
    rw [ok c]
    simp [Dafny.Map.empty]
  subst hl
  rfl

@[simp] theorem issue_issuedG (o : OwnRequests) (c : Counter)
    (pay : Runtime.Message) :
    (o.issue c pay).issuedG.out = o.issuedG.out.insert c pay := by
  simp [issue]

@[simp] theorem issue_low (o : OwnRequests) (c : Counter)
    (pay : Runtime.Message) : (o.issue c pay).low = o.low := rfl

def prune (o : OwnRequests) (b : Counter) : OwnRequests :=
  { issuedG := o.issuedG,
    live := if o.low < b then o.live.filter (fun c => decide (c ≥ b))
      else o.live,
    low := if o.low < b then b else o.low,
    liveOk := fun c => by
      by_cases h : o.low < b
      · simp only [h, ↓reduceIte]
        rw [Dafny.Map.get?_filter, o.liveOk c]
        by_cases hc : b ≤ c
        · have hl : o.low ≤ c := Nat.le_trans (Nat.le_of_lt h) hc
          simp [hc, hl]
        · simp [hc]
      · simp only [h, ↓reduceIte]
        exact o.liveOk c }

@[simp] theorem prune_issuedG (o : OwnRequests) (b : Counter) :
    (o.prune b).issuedG = o.issuedG := rfl

end OwnRequests

structure Node where
  params : FrontendAPI.Parameters
  time : Time
  sent : Time
  own : OwnRequests
  nextCounter : Counter
  submitted : Counter
  notified : Counter
  replies : FrontendAPI.Replies
  kept : FrontendAPI.Kept
  epochs : Dafny.Map NodeID Nat
  view : Nat

noncomputable instance : DecidableEq Node := Classical.decEq _

instance : Repr Node :=
  ⟨fun n _ => s!"<frontend node {n.params.id}: next {n.nextCounter}, " ++
    s!"submitted {n.submitted}, low {n.own.low}, notified {n.notified}, " ++
    s!"view {n.view}>"⟩

noncomputable abbrev Node.issued (node : Node) :
    Dafny.Map Counter Runtime.Message :=
  node.own.issuedG.out

abbrev Node.live (node : Node) : Dafny.Map Counter Runtime.Message :=
  node.own.live

abbrev Node.low (node : Node) : Counter :=
  node.own.low

@[simp] theorem issued_issue (n : Node) (c : Counter) (pay : Runtime.Message)
    (k : Counter) :
    ({ n with own := n.own.issue c pay, nextCounter := k }).issued =
      n.issued.insert c pay :=
  OwnRequests.issue_issuedG n.own c pay

@[simp] theorem low_issue (n : Node) (c : Counter) (pay : Runtime.Message)
    (k : Counter) :
    ({ n with own := n.own.issue c pay, nextCounter := k }).low = n.low := rfl

def init (params : FrontendAPI.Parameters) : Node :=
  { params := params, time := 0, sent := 0, own := OwnRequests.empty,
    nextCounter := 0, submitted := 0, notified := 0, replies := Dafny.Map.empty,
    kept := NatMap.empty, epochs := Dafny.Map.empty, view := 0 }

instance : Inhabited Node := ⟨init default⟩

def empty (_params : FrontendAPI.Parameters) (_node : Node) : Bool :=
  false

def encodeMessage (msg : FrontendAPI.Message) : Codec.BytesT :=
  match msg with
  | .request src raw => [0].toByteArray ++ StreamCodec.encodeNat src ++ raw
  | .rawRequest cnt pay => [1].toByteArray ++ StreamCodec.encodeNat cnt ++ pay
  | .reply replier raw => [2].toByteArray ++ StreamCodec.encodeNat replier ++ raw
  | .rawReply issuer cnt epoch result =>
    [3].toByteArray ++ StreamCodec.encodeNat issuer ++
      (StreamCodec.encodeNat cnt ++ (StreamCodec.encodeNat epoch ++ result))

def decodeMessage (data : Codec.BytesT) : Option FrontendAPI.Message :=
  if h : data.size < 1 then
    none
  else if data[0]'(by omega) = 0 then
    let (src, rest) := StreamCodec.decodeNat (data.drop 1)
    some (.request src rest)
  else if data[0]'(by omega) = 1 then
    let (cnt, rest) := StreamCodec.decodeNat (data.drop 1)
    some (.rawRequest cnt rest)
  else if data[0]'(by omega) = 2 then
    let (replier, rest) := StreamCodec.decodeNat (data.drop 1)
    some (.reply replier rest)
  else if data[0]'(by omega) = 3 then
    let (issuer, rest) := StreamCodec.decodeNat (data.drop 1)
    let (cnt, rest2) := StreamCodec.decodeNat rest
    let (epoch, rest3) := StreamCodec.decodeNat rest2
    some (.rawReply issuer cnt epoch rest3)
  else
    none

def decodeMessageImpl (data : Codec.BytesT) : Option FrontendAPI.Message :=
  if h : data.size < 1 then
    none
  else
    let b := data[0]'(by omega)
    let r := StreamCodec.decodeNatAt data 1
    if b = 0 then
      some (.request r.1 (data.drop r.2))
    else if b = 1 then
      some (.rawRequest r.1 (data.drop r.2))
    else if b = 2 then
      some (.reply r.1 (data.drop r.2))
    else if b = 3 then
      let r2 := StreamCodec.decodeNatAt data r.2
      let r3 := StreamCodec.decodeNatAt data r2.2
      some (.rawReply r.1 r2.1 r3.1 (data.drop r3.2))
    else
      none

@[csimp] theorem decodeMessage_eq_impl :
    @decodeMessage = @decodeMessageImpl := by
  funext data
  unfold decodeMessage decodeMessageImpl
  by_cases h : data.size < 1
  · simp [h]
  · simp only [h, ↓reduceDIte, StreamCodec.decodeNatAt_spec]

def encodeMessageTo (buf : Codec.BytesT) (msg : FrontendAPI.Message) :
    Codec.BytesT :=
  match msg with
  | .request src raw => StreamCodec.pushNat (buf.push 0) src ++ raw
  | .rawRequest cnt pay => StreamCodec.pushNat (buf.push 1) cnt ++ pay
  | .reply replier raw => StreamCodec.pushNat (buf.push 2) replier ++ raw
  | .rawReply issuer cnt epoch result =>
    StreamCodec.pushNat (StreamCodec.pushNat (StreamCodec.pushNat (buf.push 3)
      issuer) cnt) epoch ++ result

theorem encodeMessageTo_spec (buf : Codec.BytesT) (msg : FrontendAPI.Message) :
    encodeMessageTo buf msg = buf ++ encodeMessage msg := by
  cases msg <;> exact ByteArray.ext_toList (by
    simp [encodeMessageTo, encodeMessage, StreamCodec.pushNat_eq])

def encodeMessageImpl (msg : FrontendAPI.Message) : Codec.BytesT :=
  let n := match msg with
    | .request _ raw => raw.size
    | .rawRequest _ pay => pay.size
    | .reply _ raw => raw.size
    | .rawReply _ _ _ result => result.size
  encodeMessageTo (ByteArray.emptyWithCapacity (n + 24)) msg

@[csimp] theorem encodeMessage_eq_impl :
    @encodeMessage = @encodeMessageImpl := by
  funext msg
  simp only [encodeMessageImpl, encodeMessageTo_spec]
  exact ByteArray.ext_toList (by simp [ByteArray.emptyWithCapacity]; rfl)

def decodeMessageAt (data : Codec.BytesT) (i : Nat) :
    Option FrontendAPI.Message :=
  if h : i < data.size then
    let b := data[i]
    let r := StreamCodec.decodeNatAt data (i + 1)
    if b = 0 then
      some (.request r.1 (data.extract r.2 data.size))
    else if b = 1 then
      some (.rawRequest r.1 (data.extract r.2 data.size))
    else if b = 2 then
      some (.reply r.1 (data.extract r.2 data.size))
    else if b = 3 then
      let r2 := StreamCodec.decodeNatAt data r.2
      let r3 := StreamCodec.decodeNatAt data r2.2
      some (.rawReply r.1 r2.1 r3.1 (data.extract r3.2 data.size))
    else
      none
  else
    none

theorem decodeMessageAt_spec (data : Codec.BytesT) (i : Nat) :
    decodeMessageAt data i = decodeMessage (data.drop i) := by
  unfold decodeMessage decodeMessageAt
  by_cases h0 : i < data.size
  · have h0' : ¬ data.size - i < 1 := by omega
    simp only [h0, h0', ↓reduceDIte, ByteArray.size_drop,
      ByteArray.getElem_drop, Nat.add_zero, ByteArray.drop_drop,
      StreamCodec.decodeNatAt_spec, ByteArray.extract_size]
  · have h0' : data.size - i < 1 := by omega
    simp [h0, h0']

def messageCodec : Codec.Bytes FrontendAPI.Message :=
  { enc := encodeMessage, dec := decodeMessage }

theorem decodeMessage_encodeMessage (msg : FrontendAPI.Message) :
    decodeMessage (encodeMessage msg) = some msg := by
  cases msg <;> simp [encodeMessage, decodeMessage]

theorem codec_invertible : Codec.Invertible messageCodec := by
  intro x
  simp [Codec.invertibleFor, messageCodec, decodeMessage_encodeMessage]

def transmitOwn {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (node : Node)
    (sys : NodeRuntime.Procedures Env LazySig) (env : Env) (cnt : Counter) :
      Env :=
  if h : cnt ∈ node.live then
    let raw := codec.enc (.rawRequest (cnt := cnt) (pay := node.live.get cnt h))
    let sig := sys.sign raw
    let msg := codec.enc (.request (src := node.params.id) (raw := raw))
    RuntimeLibrary.transmitTo sys.transmit env msg [sig] node.params.replicas.reverse
  else
    env

def transmitOwnTo {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (cnt : Counter) (d : NodeID) : Env :=
  if h : cnt ∈ node.live then
    let raw := codec.enc (.rawRequest (cnt := cnt) (pay := node.live.get cnt h))
    let sig := sys.sign raw
    let msg := codec.enc (.request (src := node.params.id) (raw := raw))
    sys.transmit env d msg [sig]
  else
    env

def primary (node : Node) : NodeID :=
  node.params.replicas.getD (ProtocolDefinitions.leader (leader0 := node.params.leader0)
    (size := node.params.replicas.length) (view := node.view)) 0

def submit {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (node : Node)
    (sys : NodeRuntime.Procedures Env LazySig) (env : Env) (expected : Counter)
    (budget : Nat) (p : NodeID) : Node × Env :=
  if h : budget = 0 ∨ node.submitted ≥ node.nextCounter ∨
      node.submitted ≥ expected + node.params.allotment then
    (node, env)
  else
    let env' := transmitOwnTo codec node sys env node.submitted p
    submit codec { node with submitted := node.submitted + 1 } sys env'
        expected (budget - 1) p
termination_by budget
decreasing_by omega

def retransmit {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (node : Node)
    (sys : NodeRuntime.Procedures Env LazySig) (env : Env) (cnt : Counter)
    (budget : Nat) : Env :=
  if h : budget = 0 then
    env
  else
    let env' := transmitOwn codec node sys env cnt
    retransmit codec node sys env' (cnt + 1) (budget - 1)
termination_by budget
decreasing_by omega

def idle (node : Node) : Bool :=
  node.submitted == 0

def prune (node : Node) (e : Counter) : Node :=
  { node with own := node.own.prune (FrontendAPI.pruneBound node.low node.submitted e) }

def pruneImpl (node : Node) (e : Counter) : Node :=
  let b := FrontendAPI.pruneBound node.low node.submitted e
  if node.own.low < b then { node with own := node.own.prune b } else node

@[csimp] theorem prune_eq_impl : @prune = @pruneImpl := by
  funext node e
  unfold prune pruneImpl
  simp only []
  split
  · rfl
  · next h =>
    have : node.own.prune (FrontendAPI.pruneBound node.low node.submitted e) = node.own := by
      unfold OwnRequests.prune
      simp only [h, ↓reduceIte]
    rw [this]

@[simp] theorem prune_issued (node : Node) (e : Counter) :
    (prune node e).issued = node.issued :=
  rfl

theorem le_pruneBound (low submitted e : Counter) :
    low ≤ FrontendAPI.pruneBound low submitted e := by
  unfold FrontendAPI.pruneBound
  dsimp only
  split_ifs <;> first | exact Nat.le_of_lt ‹_› | exact Nat.le_refl _

theorem prune_low (node : Node) (e : Counter) : (prune node e).low =
    FrontendAPI.pruneBound node.low node.submitted e := by
  have h := le_pruneBound node.low node.submitted e
  show (if node.low < FrontendAPI.pruneBound node.low node.submitted e then _ else
        node.low) = _
  split
  · rfl
  · exact Nat.le_antisymm h (Nat.le_of_not_lt ‹_›)

def replyOne {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (self : NodeID)
    (epoch : Nat) (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (kr : Key × Runtime.Message) : Env :=
  let raw := codec.enc (.rawReply kr.1.1 kr.1.2 epoch kr.2)
  sys.transmit env kr.1.1 (codec.enc (.reply self raw)) [sys.sign raw]

def replyAll {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (self : NodeID)
    (epoch : Nat) (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (rs : List (Key × Runtime.Message)) : Env :=
  rs.foldl (replyOne codec self epoch sys) env

def rereply (codec : Codec.Bytes FrontendAPI.Message) (size : Nat) (verify : Verifier)
    (kept : FrontendAPI.Kept) (evt : Event) : Option (Key × Runtime.Message) :=
  match evt with
  | .message msg sigs =>
    match sigs with
    | [sig] =>
      match codec.dec msg with
      | some (.request src raw) =>
        match codec.dec raw with
        | some (.rawRequest cnt _) =>
          if src < size then
            match (kept.getD src Dafny.Map.empty).get? cnt with
            | some r => if verify src raw sig () then some ((src, cnt), r) else none
            | none => none
          else none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def lookupNat {V : Type} (k : Nat) : List (Sigma fun _ : Nat => V) → Option V
  | [] => none
  | e :: t => if e.1 == k then some e.2 else lookupNat k t

theorem lookupNat_eq {V : Type} (k : Nat) (l : List (Sigma fun _ : Nat => V)) :
    lookupNat k l = l.dlookup k := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨k', v⟩
    by_cases h : k' = k
    · subst h; simp [lookupNat, List.dlookup_cons_eq]
    · simp only [lookupNat, beq_iff_eq, h, ↓reduceIte, ih]
      exact (List.dlookup_cons_ne t ⟨k', v⟩ (Ne.symm h)).symm

def getNat {V : Type} (m : Dafny.Map Nat V) (k : Nat) : Option V :=
  Finmap.liftOn m (fun a => lookupNat k a.entries) (fun a b hp => by
    simp only [lookupNat_eq]
    exact AList.perm_lookup hp)

theorem getNat_eq {V : Type} (m : Dafny.Map Nat V) (k : Nat) :
    getNat m k = m.get? k := by
  unfold getNat Dafny.Map.get?
  induction m using Finmap.induction_on with
  | H a => simp [lookupNat_eq, Finmap.lookup, AList.lookup]

def rereplyImpl (codec : Codec.Bytes FrontendAPI.Message) (size : Nat) (verify : Verifier)
    (kept : FrontendAPI.Kept) (evt : Event) : Option (Key × Runtime.Message) :=
  match evt with
  | .message msg sigs =>
    match sigs with
    | [sig] =>
      match codec.dec msg with
      | some (.request src raw) =>
        match codec.dec raw with
        | some (.rawRequest cnt _) =>
          if src < size then
            match (match kept.get? src with
                   | none => none
                   | some inner => getNat inner cnt) with
            | some r => if verify src raw sig () then some ((src, cnt), r) else none
            | none => none
          else none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

theorem keptLookup (kept : FrontendAPI.Kept) (src cnt : Nat) :
    (kept.getD src Dafny.Map.empty).get? cnt =
      (match kept.get? src with
       | none => none
       | some inner => getNat inner cnt) := by
  rw [NatMap.getD_eq]
  cases kept.get? src with
  | none => exact Dafny.Map.get?_empty cnt
  | some inner => exact (getNat_eq inner cnt).symm

@[csimp] theorem rereply_eq_impl : @rereply = @rereplyImpl := by
  funext codec size verify kept evt
  unfold rereply rereplyImpl
  simp only [keptLookup]

def readReply (codec : Codec.Bytes FrontendAPI.Message) (size : Nat) (verify : Verifier)
    (msg : Runtime.Message) (sigs : List Signature) : Option FrontendAPI.ReplyReading :=
  match sigs with
  | [sig] =>
    match codec.dec msg with
    | some (.reply h raw) =>
      match codec.dec raw with
      | some (.rawReply i c _ r) =>
        if h < size then
          if verify h raw sig () then some (h, i, c, r) else none
        else none
      | _ => none
    | _ => none
  | _ => none

def readReplyEvt (codec : Codec.Bytes FrontendAPI.Message) (size : Nat) (verify : Verifier)
    (evt : Event) : Option FrontendAPI.ReplyReading :=
  match evt with
  | .message msg sigs => readReply codec size verify msg sigs
  | _ => none

def readReplyRel (codec : Codec.Bytes FrontendAPI.Message) (size : Nat)
    (verify : Verifier) (self : Nat) (notified submitted : Counter)
    (replies : FrontendAPI.Replies) (evt : Event) :
    Option FrontendAPI.ReplyReading :=
  match evt with
  | .message msg [sig] =>
    match codec.dec msg with
    | some (.reply h raw) =>
      match codec.dec raw with
      | some (.rawReply i c _ r) =>
        if h < size then
          if i = self ∧ notified ≤ c ∧ c < submitted ∧
              (replies.getD c Dafny.Map.empty).get? h = none then
            if verify h raw sig () then some (h, i, c, r) else none
          else none
        else none
      | _ => none
    | _ => none
  | _ => none

theorem collect_readReplyRel (codec : Codec.Bytes FrontendAPI.Message)
    (size : Nat) (verify : Verifier) (reps : List NodeID) (self : Nat)
    (notified submitted : Counter) (replies : FrontendAPI.Replies)
    (evt : Event) :
    FrontendAPI.collect reps self notified submitted replies
        (readReplyRel codec size verify self notified submitted replies evt) =
      FrontendAPI.collect reps self notified submitted replies
        (readReplyEvt codec size verify evt) := by
  unfold readReplyRel readReplyEvt readReply
  rcases evt with _ | _ | ⟨msg, sigs⟩ <;> try rfl
  rcases sigs with _ | ⟨sig, _ | _⟩ <;> try rfl
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split_ifs <;> simp_all [FrontendAPI.collect]

def replyEpoch (codec : Codec.Bytes FrontendAPI.Message) (evt : Event) : Option Nat :=
  match evt with
  | .message msg _ =>
    match codec.dec msg with
    | some (.reply _ raw) =>
      match codec.dec raw with
      | some (.rawReply _ _ ep _) => some ep
      | _ => none
    | _ => none
  | _ => none

def vouched (reps : List NodeID) (es : Dafny.Map NodeID Nat) : Nat :=
  reps.foldl (fun acc h =>
    match es.get? h with
    | some e =>
      if decide (acc < e) && Quorum.superminority reps.length
          (reps.countP (fun h' => decide (e ≤ es.getD h' 0)))
      then e else acc
    | none => acc) 0

def trackView {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (node0 : Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context LazySig)
    (rd : Option FrontendAPI.ReplyReading) : Dafny.Map NodeID Nat × Nat :=
  match rd with
  | some (h, i, _, _) =>
    if i = node0.params.id then
      match replyEpoch codec rt.evt with
      | some ep =>
        let es := node0.epochs.insert h (max (node0.epochs.getD h 0) ep)
        (es, max node0.view (vouched node0.params.replicas es))
      | none => (node0.epochs, node0.view)
    else (node0.epochs, node0.view)
  | none => (node0.epochs, node0.view)

def skipsReplies {Env LazySig : Type} (_node0 : Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context LazySig) : Bool :=
  match rt.evt with
  | .timeout _ => true
  | _ => false

def collectEvt {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (node0 : Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context LazySig) :
    Counter × FrontendAPI.Replies × List (Counter × Runtime.Message) :=
  FrontendAPI.collect node0.params.replicas node0.params.id node0.notified
    node0.submitted node0.replies
    (readReplyEvt codec node0.params.size rt.sys.verify rt.evt)

def viewEvt {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (node0 : Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context LazySig) :
    Dafny.Map NodeID Nat × Nat :=
  trackView codec node0 rt (readReplyRel codec node0.params.size rt.sys.verify
    node0.params.id node0.notified node0.submitted node0.replies rt.evt)

def replyNodeCol {Env LazySig : Type} (node0 node1 : Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context LazySig)
    (col : Counter × FrontendAPI.Replies × List (Counter × Runtime.Message))
    (vw : Dafny.Map NodeID Nat × Nat) : Node :=
  if skipsReplies node0 rt = true then node1 else
    { node1 with
      kept := FrontendAPI.keepResults node0.params.allotment node0.kept (rt.ctx.results ()),
      notified := col.1, replies := col.2.1, epochs := vw.1, view := vw.2 }

def notifiedOf {Env LazySig : Type} (node0 : Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context LazySig)
    (col : Counter × FrontendAPI.Replies × List (Counter × Runtime.Message)) : Counter :=
  if skipsReplies node0 rt = true then node0.notified else col.1

def replyNode {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (node0 node1 : Node) (rt : NodeRuntime.Input Env FrontendAPI.Context LazySig) :
    Node :=
  replyNodeCol node0 node1 rt (collectEvt codec node0 rt) (viewEvt codec node0 rt)

def replyEnv {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (node0 : Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context LazySig) (env : Env) : Env :=
  if skipsReplies node0 rt = true then env else
    let env1 := replyAll codec node0.params.id (rt.ctx.epoch ()) rt.sys env
      (rt.ctx.results ())
    match rereply codec node0.params.size rt.sys.verify node0.kept rt.evt with
    | some kr => replyOne codec node0.params.id (rt.ctx.epoch ()) rt.sys env1 kr
    | none => env1

@[inline]
def replyStep {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (node0 node1 : Node) (rt : NodeRuntime.Input Env FrontendAPI.Context LazySig)
    (env : Env) : Node × Env :=
  (replyNode codec node0 node1 rt, replyEnv codec node0 rt env)

def issueStep (node : Node) (ctx : FrontendAPI.Context) (evt : Event) : Node :=
  match evt with
  | .interrupt =>
    match ctx.interrupt () with
    | .sendRequest pay =>
      { node with own := node.own.issue node.nextCounter pay,
                  nextCounter := node.nextCounter + 1 }
    | .noop => node
  | _ => node

def submitBudget (node : Node) : Nat :=
  if node.nextCounter ≥ node.submitted then node.nextCounter - node.submitted
  else 0

@[inline]
def ownStep {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (rt : NodeRuntime.Input Env FrontendAPI.Context LazySig)
    (e : Counter) : Node × Env :=
  match rt.evt with
  | .timeout etime =>
    if idle node then
      (node, rt.env)
    else
      let time := if etime > node.time then etime else node.time
      let due := decide (node.sent + node.params.duration < time)
      let env1 := if due && decide (e < node.submitted) then
          retransmit codec node rt.sys rt.env e
              (node.submitted - e)
        else rt.env
      ({ node with time := time, sent := if due then time else node.sent },
          env1)
  | _ =>
    let node1 := issueStep node rt.ctx rt.evt
    let budget := submitBudget node1
    let (node2, env) := submit codec node1 rt.sys rt.env e budget (primary node)
    if node2.submitted > node1.submitted then
      let time :=
          if rt.sys.clock () > node2.time then rt.sys.clock () else node2.time
      let sent := if e == node1.submitted then time else node2.sent
      (prune { node2 with time := time, sent := sent } e, env)
    else
      (prune node2 e, env)

@[inline]
def handleHelper {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (rt : NodeRuntime.Input Env FrontendAPI.Context LazySig) :
    Node × Env :=
  let rd := readReplyRel codec node.params.size rt.sys.verify node.params.id
    node.notified node.submitted node.replies rt.evt
  let col := FrontendAPI.collect node.params.replicas node.params.id node.notified
    node.submitted node.replies rd
  let r := ownStep codec node rt (notifiedOf node rt col)
  (replyNodeCol node r.1 rt col (trackView codec node rt rd),
    replyEnv codec node rt r.2)

theorem handleHelper_eq {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (rt : NodeRuntime.Input Env FrontendAPI.Context LazySig) :
    handleHelper codec node rt =
      replyStep codec node
        (ownStep codec node rt (notifiedOf node rt (collectEvt codec node rt))).1
        rt (ownStep codec node rt (notifiedOf node rt (collectEvt codec node rt))).2 := by
  simp only [handleHelper, replyStep, replyNode, collectEvt, viewEvt,
    collect_readReplyRel]

@[inline]
def handle {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) :
    Runtime.Handler Node Env FrontendAPI.Context LazySig :=
  fun (node : Node) (rt : Runtime.Input Env FrontendAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

def freshCounter (node : Node) (_ : Unit) : Counter :=
  node.nextCounter

def ingress {LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) (_ : Unit) :
    Option FrontendAPI.Ingress :=
  match input.evt with
  | .message emsg esigs =>
    if h : esigs.length = 1 then
      match codec.dec emsg with
      | some (.request src raw) =>
        match codec.dec raw with
        | some (.rawRequest cnt pay) =>
          if src ≥ node.params.size then none
          else
            let sig := esigs[0]'(by omega)
            some { key := (src, cnt),
                   val := ClientValueCodec.encode
                     { src := src, cnt := cnt, pay := pay },
                   proof := RuntimeLibrary.packPair emsg sig,
                   ok := input.sys.verify src raw sig }
        | _ => none
      | _ => none
    else none
  | _ => none

def checkRequest {LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (rt : NodeRuntime.QueryInput LazySig) (vproof : ViewProof) :
    RuntimeLibrary.FutureOption ProtocolDefinitions.Value :=
  if ClientValueCodec.isBatch vproof then RuntimeLibrary.futureNone else
  let res := RuntimeLibrary.unpackPair vproof
  match res with
  | none => RuntimeLibrary.futureNone
  | some (m, sig) =>
    let om := codec.dec m
    match om with
    | some (.request src raw) =>
      let oraw := codec.dec raw
      match oraw with
      | some (.rawRequest cnt pay) =>
        if src ≥ node.params.size then
          RuntimeLibrary.futureNone
        else
          let val :=
              ClientValueCodec.encode { src := src, cnt := cnt, pay := pay }
          RuntimeLibrary.FutureOption.guard (rt.sys.verify src raw sig) val
      | _ => RuntimeLibrary.futureNone
    | _ => RuntimeLibrary.futureNone

def feDec (d : Codec.BytesT) : Option FrontendAPI.Message :=
  if h : 0 < d.size then
    if d[0] = 0 then decodeMessageAt d 1 else none
  else none

def reqOf : Option FrontendAPI.Message → Option (NodeID × Runtime.Message)
  | some (.request src raw) => some (src, raw)
  | _ => none

def rawOf : Option FrontendAPI.Message → Option (Counter × Runtime.Message)
  | some (.rawRequest cnt pay) => some (cnt, pay)
  | _ => none

theorem le_decodeNatIn (V : ByteArray) (i stop : Nat) :
    i ≤ (StreamCodec.decodeNatIn V i stop).2 := by
  rw [StreamCodec.decodeNatIn_eq_digits]; exact StreamCodec.le_natEndIn _ _ _

theorem decodeNatAt_extract (V : ByteArray) (a b i : Nat) (hb : b ≤ V.size) :
    StreamCodec.decodeNatAt (V.extract a b) i =
      ((StreamCodec.decodeNatIn V (a + i) b).1,
        (StreamCodec.decodeNatIn V (a + i) b).2 - a) := by
  induction h : b - (a + i) using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rw [StreamCodec.decodeNatAt, StreamCodec.decodeNatIn]
    by_cases hi : a + i < b
    · have hs : i < (V.extract a b).size := by
        rw [ByteArray.size_extract]; omega
      have hv : a + i < V.size := by omega
      simp only [hs, ↓reduceDIte, hi, hv, and_self, ByteArray.getElem_extract]
      split
      · ext <;> simp; omega
      · rw [ih (b - (a + (i + 1))) (by omega) (i + 1) rfl]
        simp only [Nat.add_assoc]
    · have hs : ¬ i < (V.extract a b).size := by
        rw [ByteArray.size_extract]; omega
      simp only [hs, ↓reduceDIte, hi, false_and]
      ext <;> simp

theorem extract_tail (V : ByteArray) (a x b : Nat) (h1 : a ≤ x) (_h2 : x ≤ b)
    (hb : b ≤ V.size) :
    (V.extract a b).extract (x - a) (V.extract a b).size = V.extract x b := by
  rw [ByteArray.extract_extract, ByteArray.size_extract]
  congr 1 <;> omega

theorem reqOf_feDec (V : ByteArray) (p q : Nat) (hq : q ≤ V.size) :
    reqOf (feDec (V.extract p q)) =
      if h : p + 1 < q then
        if V[p]'(by omega) = 0 ∧ V[p + 1]'(by omega) = 0 then
          some ((StreamCodec.decodeNatIn V (p + 2) q).1,
            V.extract (StreamCodec.decodeNatIn V (p + 2) q).2 q)
        else none
      else none := by
  have hsz : (V.extract p q).size = q - p := by
    rw [ByteArray.size_extract]; omega
  unfold feDec decodeMessageAt
  by_cases h : p + 1 < q
  · have h0 : 0 < (V.extract p q).size := by omega
    have h1 : 1 < (V.extract p q).size := by omega
    have hle := le_decodeNatIn V (p + 2) q
    have hge := StreamCodec.decodeNatIn_le V (p + 2) q (by omega)
    simp only [h0, h1, h, ↓reduceDIte, ByteArray.getElem_extract, Nat.add_zero,
      decodeNatAt_extract V p q _ hq, show p + (1 + 1) = p + 2 by omega]
    rw [extract_tail V p _ q (by omega) hge hq]
    by_cases ha : V[p]'(by omega) = 0
    · by_cases hb : V[p + 1]'(by omega) = 0
      · simp [ha, hb, reqOf]
      · simp only [ha, hb, and_false, ↓reduceIte]
        split <;> (try split) <;> (try split) <;> simp_all [reqOf]
    · simp [ha, reqOf]
  · by_cases h0 : 0 < (V.extract p q).size
    · have h1 : ¬ 1 < (V.extract p q).size := by omega
      simp only [h0, h1, h, ↓reduceDIte]
      split <;> rfl
    · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h)]; rfl

theorem rawOf_feDec (V : ByteArray) (p q : Nat) (hq : q ≤ V.size) :
    rawOf (feDec (V.extract p q)) =
      if h : p + 1 < q then
        if V[p]'(by omega) = 0 ∧ V[p + 1]'(by omega) = 1 then
          some ((StreamCodec.decodeNatIn V (p + 2) q).1,
            V.extract (StreamCodec.decodeNatIn V (p + 2) q).2 q)
        else none
      else none := by
  have hsz : (V.extract p q).size = q - p := by
    rw [ByteArray.size_extract]; omega
  unfold feDec decodeMessageAt
  by_cases h : p + 1 < q
  · have h0 : 0 < (V.extract p q).size := by omega
    have h1 : 1 < (V.extract p q).size := by omega
    have hle := le_decodeNatIn V (p + 2) q
    have hge := StreamCodec.decodeNatIn_le V (p + 2) q (by omega)
    simp only [h0, h1, h, ↓reduceDIte, ByteArray.getElem_extract, Nat.add_zero,
      decodeNatAt_extract V p q _ hq, show p + (1 + 1) = p + 2 by omega]
    rw [extract_tail V p _ q (by omega) hge hq]
    by_cases ha : V[p]'(by omega) = 0
    · by_cases hb : V[p + 1]'(by omega) = 1
      · simp [ha, hb, rawOf]
      · simp only [ha, hb, and_false, ↓reduceIte]
        split <;> (try split) <;> (try split) <;> simp_all [rawOf]
    · simp [ha, rawOf]
  · by_cases h0 : 0 < (V.extract p q).size
    · have h1 : ¬ 1 < (V.extract p q).size := by omega
      simp only [h0, h1, h, ↓reduceDIte]
      split <;> rfl
    · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h)]; rfl

def checkRequestFast {LazySig : Type} (node : Node)
    (rt : NodeRuntime.QueryInput LazySig) (vproof : ViewProof) :
    RuntimeLibrary.FutureOption ProtocolDefinitions.Value :=
  if ClientValueCodec.isBatch vproof then RuntimeLibrary.futureNone else
  let r := StreamCodec.decodeNatAt vproof 0
  if hr : r.1 ≤ vproof.size - r.2 then
    if h1 : r.2 + 1 < r.2 + r.1 then
      if vproof[r.2]'(by omega) = 0 ∧ vproof[r.2 + 1]'(by omega) = 0 then
        let s := StreamCodec.decodeNatIn vproof (r.2 + 2) (r.2 + r.1)
        if h2 : s.2 + 1 < r.2 + r.1 then
          if vproof[s.2]'(by omega) = 0 ∧ vproof[s.2 + 1]'(by omega) = 1 then
            if s.1 ≥ node.params.size then
              RuntimeLibrary.futureNone
            else
              let c := StreamCodec.decodeNatIn vproof (s.2 + 2) (r.2 + r.1)
              let buf := StreamCodec.pushNat (StreamCodec.pushNat
                (ByteArray.emptyWithCapacity (r.2 + r.1 - c.2 + 20)) s.1) c.1
              RuntimeLibrary.FutureOption.guard
                (rt.sys.verify s.1 (vproof.extract s.2 (r.2 + r.1))
                  (vproof.extract (r.2 + r.1) vproof.size))
                (vproof.copySlice c.2 buf buf.size (r.2 + r.1 - c.2) false)
          else RuntimeLibrary.futureNone
        else RuntimeLibrary.futureNone
      else RuntimeLibrary.futureNone
    else RuntimeLibrary.futureNone
  else RuntimeLibrary.futureNone

theorem checkRequest_reqOf {LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (rt : NodeRuntime.QueryInput LazySig) (vproof : ViewProof) :
    checkRequest codec node rt vproof =
      if ClientValueCodec.isBatch vproof then RuntimeLibrary.futureNone else
      match RuntimeLibrary.unpackPair vproof with
      | none => RuntimeLibrary.futureNone
      | some (m, sig) =>
        match reqOf (codec.dec m) with
        | some (src, raw) =>
          match rawOf (codec.dec raw) with
          | some (cnt, pay) =>
            if src ≥ node.params.size then RuntimeLibrary.futureNone
            else RuntimeLibrary.FutureOption.guard (rt.sys.verify src raw sig)
              (ClientValueCodec.encode { src := src, cnt := cnt, pay := pay })
          | none => RuntimeLibrary.futureNone
        | none => RuntimeLibrary.futureNone := by
  unfold checkRequest
  split
  · rfl
  · rcases RuntimeLibrary.unpackPair vproof with _ | ⟨m, sig⟩
    · rfl
    · dsimp only
      rcases codec.dec m with _ | ⟨src, raw⟩ | _ | _ | _ <;> try rfl
      dsimp only [reqOf]
      rcases codec.dec raw with _ | _ | ⟨cnt, pay⟩ | _ | _ <;> rfl

theorem copySlice_end (V buf : ByteArray) (p q : Nat) (hp : p ≤ q)
    (_hq : q ≤ V.size) :
    V.copySlice p buf buf.size (q - p) false = buf ++ V.extract p q := by
  rw [ByteArray.copySlice_eq_append]
  apply ByteArray.ext_toList
  simp only [ByteArray.toList_data_append, ByteArray.toList_data_extract,
    List.drop_zero]
  have : buf.data.size = buf.size := rfl
  rw [show p + (q - p) = q by omega, this]
  simp [List.take_of_length_le]

theorem checkRequest_eq_fast {LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (hdec : ∀ d, codec.dec d = feDec d) (node : Node)
    (rt : NodeRuntime.QueryInput LazySig) :
    checkRequest codec node rt = checkRequestFast node rt := by
  funext vproof
  rw [checkRequest_reqOf]
  unfold checkRequestFast
  split
  · rfl
  rw [RuntimeLibrary.unpackPair_eq_impl]
  unfold RuntimeLibrary.unpackPairImpl
  dsimp only
  obtain ⟨n, a, hr⟩ : ∃ n a, StreamCodec.decodeNatAt vproof 0 = (n, a) :=
    ⟨_, _, rfl⟩
  simp only [hr]
  have ha : a ≤ vproof.size := by
    have := StreamCodec.decodeNatIn_le vproof 0 vproof.size (Nat.zero_le _)
    rw [← StreamCodec.decodeNatAt_eq_in, hr] at this; exact this
  by_cases hn : n ≤ vproof.size - a
  · have hb : a + n ≤ vproof.size := by omega
    simp only [hn, ↓reduceIte, ↓reduceDIte, hdec, reqOf_feDec vproof a (a + n) hb]
    by_cases h1 : a + 1 < a + n
    · simp only [h1, ↓reduceDIte]
      by_cases ht : vproof[a]'(by omega) = 0 ∧ vproof[a + 1]'(by omega) = 0
      · simp only [ht, and_self, ↓reduceIte]
        have hle := le_decodeNatIn vproof (a + 2) (a + n)
        have hge := StreamCodec.decodeNatIn_le vproof (a + 2) (a + n) (by omega)
        obtain ⟨src, j, hs⟩ : ∃ src j,
            StreamCodec.decodeNatIn vproof (a + 2) (a + n) = (src, j) :=
          ⟨_, _, rfl⟩
        rw [hs] at hle hge
        simp only [hs]
        rw [rawOf_feDec vproof j (a + n) hb]
        by_cases h2 : j + 1 < a + n
        · simp only [h2, ↓reduceDIte]
          by_cases hu : vproof[j]'(by omega) = 0 ∧ vproof[j + 1]'(by omega) = 1
          · simp only [hu, and_self, ↓reduceIte]
            split
            · rfl
            · have hle2 := le_decodeNatIn vproof (j + 2) (a + n)
              have hge2 := StreamCodec.decodeNatIn_le vproof (j + 2) (a + n) (by omega)
              congr 1
              rw [copySlice_end _ _ _ _ hge2 hb]
              exact ByteArray.ext_toList (by
                simp [ClientValueCodec.encode, StreamCodec.pushNat_eq,
                  ByteArray.emptyWithCapacity]; rfl)
          · simp [hu]
        · simp [h2]
      · simp [ht]
    · simp [h1]
  · simp [hn]

def readRequest {LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) (vproof : ViewProof) :
    Option FrontendAPI.Ingress :=
  if ClientValueCodec.isBatch vproof then none else
  match RuntimeLibrary.unpackPair vproof with
  | none => none
  | some (m, sig) =>
    match codec.dec m with
    | some (.request src raw) =>
      match codec.dec raw with
      | some (.rawRequest cnt pay) =>
        if src ≥ node.params.size then none
        else
          some { key := (src, cnt),
                 val := ClientValueCodec.encode
                   { src := src, cnt := cnt, pay := pay },
                 proof := vproof,
                 ok := input.sys.verify src raw sig }
      | _ => none
    | _ => none

def accepted {LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) (_ : Unit) :
    List (Counter × Runtime.Message) :=
  (FrontendAPI.collect node.params.replicas node.params.id node.notified node.submitted
    node.replies (readReplyRel codec node.params.size input.sys.verify
      node.params.id node.notified node.submitted node.replies input.evt)).2.2

@[inline]
def interfaceHelper {LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) : FrontendAPI.Query :=
  { freshCounter := freshCounter node,
    ingress := ingress codec node input,
    checkRequest := checkRequest codec node input,
    readRequest := readRequest codec node input,
    accepted := accepted codec node input }

@[inline]
def interface {LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (input : ProgramQuery.Input LazySig) : FrontendAPI.Query :=
  interfaceHelper codec node (input.atNodes node.params.dir)

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT FrontendAPI.Parameters Node Env FrontendAPI.Message
    FrontendAPI.Context LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := init, empty := empty, handle := handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf FrontendAPI.Parameters Node Env FrontendAPI.Message
    FrontendAPI.Context LazySig FrontendAPI.Query

def pp0 : FrontendAPI.Parameters :=
  { dir := default, duration := 0, allotment := 0, replicas := [], id := 0,
    leader0 := 0 }

@[inline]
def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := pp0, init := init, empty := empty, handle := handle,
    iface := interface, codec := messageCodec }

instance instIds : ProofBuilder.Params.Ids FrontendAPI.Parameters :=
  ⟨FrontendAPI.Parameters.dir, FrontendAPI.Parameters.id⟩

theorem implParamsOk_of_ui {dir : Runtime.Directory}
    {params : List (Option FrontendAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) : implParamsOkAt dir params :=
  ⟨h.1.1, h.2⟩

end FrontendImplementation
