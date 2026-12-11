import Mathlib.Data.Finset.Prod
import Framework.Netaux.SimpleNetwork
import Framework.Netaux.NodeDirectory
import Lib4.Core.Timer
import Lib4.LogManager.Spec
import Lib4.LogManager.FetchMeasure
import Lib4.Core.Spec
import Lib4.Pbft3.LogManagerImplementation
import Lib4.Pbft3.CoreImplementation

noncomputable section

open Runtime (NodeID Time Signature)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace LogManagerNetwork

abbrev State := EnumeratedNetwork.State LogManagerImplementation.Node

abbrev Transition (Nonce : Type) :=
    EnumeratedNetwork.Transition LogManagerAPI.Context Nonce

abbrev Task := EnumeratedNetwork.Task

end LogManagerNetwork

namespace LogManagerRemoveNetwork

abbrev Message := LogManagerImplementation.Message
abbrev Node := LogManagerImplementation.Node

def interpretParams (nodes : List (Option Node)) :
    AbstractLogManager.Parameters :=
  let honest := EnumeratedNetwork.honestNodes nodes
  let id := SeqUtil.find honest
  if id < nodes.length ∧ nodes[id]!.isSome = true then
    let node := nodes[id]!.get!
    { duration := node.params.duration, capacity := node.params.capacity,
      allotment := node.params.allotment, vduration := node.params.vduration,
      leader0 := node.params.leader0, period := node.params.period,
      window := node.params.window, issuers := node.params.issuers }
  else
    { duration := 0, capacity := 0, allotment := 0, vduration := 0, leader0 :=
        0, period := 0,
      window := 0, issuers := 0 }

structure Private where
  nodes : List (Option Node)
  signed : Finset EnumeratedNetwork.Envelope

noncomputable def verifier {Nonce : Type} (crypto : Cryptosystem Nonce)
    (priv : Private) : Verifier :=
  EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes priv.nodes)
    priv.signed

noncomputable def ckVote {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : Private)
    (msg : Runtime.Message) (sigs : List Signature) :
    Option (NodeID × SeqNum × Runtime.Message) :=
  let om := codec.dec msg
  match om with
  | some (.checkpoint voter craw) =>
    if sigs.length = 1 then
      let oraw := codec.dec craw
      match oraw with
      | some (.rawCheckpoint cnum state) =>
        if EnumeratedNetwork.nodeVerify crypto
            (EnumeratedNetwork.honestNodes priv.nodes)
            priv.signed voter craw sigs[0]! () = true then
          some (voter, cnum, crypto.unhash state)
        else
          none
      | _ => none
    else
      none
  | _ => none

noncomputable def ckCheck {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : Private)
    (num : SeqNum) (cert : Runtime.Message) : Option Runtime.Message :=
  if num = 0 then
    LogManagerImplementation.checkStable codec
      (EnumeratedNetwork.nodeVerify crypto
        (EnumeratedNetwork.honestNodes priv.nodes) priv.signed)
        priv.nodes.length num
      cert ()
  else
    (LogManagerImplementation.checkStable codec
      (EnumeratedNetwork.nodeVerify crypto
        (EnumeratedNetwork.honestNodes priv.nodes) priv.signed)
        priv.nodes.length num
      cert ()).bind fun d =>
        if crypto.hash (crypto.unhash d) = d then some (crypto.unhash d)
        else none

noncomputable def nowStableOf {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : Private)
    (id : NodeID) (evt : Runtime.Event) :
    Option (SeqNum × Runtime.Message × Runtime.Message) :=
  LogManagerImplementation.nowStableHelper codec priv.nodes[id]!.get!
    { sys := { sign := EnumeratedNetwork.sign, verify := verifier crypto priv, hash := crypto.hash },
      evt := evt } ()

noncomputable def privateCall {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) :
    AbstractLogManager.PrivateCall Private :=
  { fetch := fun (msg : Runtime.Message) =>
      AbstractLogManager.fetchOf codec msg,
    decision := fun (msg : Runtime.Message) =>
      AbstractLogManager.decisionOf codec msg,
    ckvote := ckVote crypto codec,
    ckcheck := ckCheck crypto codec,
    stablemsg := fun (msg : Runtime.Message) =>
      AbstractLogManager.stableOf codec msg,
    nowstable := nowStableOf crypto codec }

def SignedCk {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (signed : Finset EnumeratedNetwork.Envelope) (id : NodeID)
    (num : SeqNum) (state : Runtime.Message) : Prop :=
  EnumeratedNetwork.Envelope.mk id
    (codec.enc (.rawCheckpoint (cnum := num) (state := crypto.hash state)))
      ∈ signed

def SignedCheckpoint {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) (id : NodeID)
    (num : SeqNum) (state : Runtime.Message) : Prop :=
  SignedCk crypto codec st.sched.signed id num state

def HonestAt (nodes : List (Option Node)) (id : NodeID) : Prop :=
  id < nodes.length ∧ nodes[id]!.isSome = true

noncomputable def ckcastNum {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (nodes : List (Option Node))
    (signed : Finset EnumeratedNetwork.Envelope) (num : SeqNum) : Dafny.Map NodeID
      Runtime.Message :=
  Dafny.Map.ofFinset ((Finset.range nodes.length).filter (fun id =>
      HonestAt nodes id ∧ ∃ state :
          Runtime.Message, SignedCk crypto codec signed id num state))
    (fun id =>
      if h : ∃ state : Runtime.Message,
          SignedCk crypto codec signed id num state then
        Classical.choose h
      else ByteArray.empty)

noncomputable def ckcastParts {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (nodes : List (Option Node))
    (signed : Finset EnumeratedNetwork.Envelope) : SeqNum →
      Option (Dafny.Map NodeID Runtime.Message) :=
  Dafny.IMap.ofPred (fun _ : SeqNum => True)
    (fun num => ckcastNum crypto codec nodes signed num)

noncomputable def ckcastOf {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) : SeqNum →
      Option (Dafny.Map NodeID Runtime.Message) :=
  ckcastParts crypto codec st.nodes st.sched.signed

def votesOf {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (recs : List CheckpointCodec.Record) : Dafny.Map NodeID Runtime.Message :=
  if recs.length = 0 then Dafny.Map.empty
  else
    (votesOf crypto codec (recs.take (recs.length - 1))).insert
      recs[recs.length - 1]!.src
      (crypto.unhash
        (LogManagerImplementation.stateOf codec recs[recs.length - 1]!.raw))
termination_by recs.length
decreasing_by simp only [List.length_take]; omega

noncomputable def clocksOf (st : LogManagerNetwork.State) :
    Dafny.Map NodeID Time :=
  st.sched.donet.filter (fun id => decide (HonestAt st.nodes id))

noncomputable def deadlineOf (created : Finset Nat) (delay : Time) : Time :=
  Set_.min_ created + delay

def voteKeyOf (codec : Codec.Bytes Message)
    (msg : Runtime.Message) : Option (NodeID × SeqNum) :=
  let om := codec.dec msg
  match om with
  | some (.checkpoint voter craw) =>
    let oraw := codec.dec craw
    match oraw with
    | some (.rawCheckpoint cnum _) => some (voter, cnum)
    | _ => none
  | _ => none

def CkEv (codec : Codec.Bytes Message)
    (e : EnumeratedNetwork.MessageEvent) (k : NodeID × NodeID × SeqNum) : Prop :=
  e.dest = k.2.1 ∧ e.src = k.1 ∧ voteKeyOf codec e.msg = some (k.1, k.2.2)

noncomputable def ckCreated
    (codec : Codec.Bytes Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (k : NodeID × NodeID × SeqNum) : Finset Nat :=
  (pendingm.filter (fun e => CkEv codec e k)).image (fun e => e.created)

def FetchEv (codec : Codec.Bytes Message)
    (e : EnumeratedNetwork.MessageEvent) (k : NodeID × NodeID × SeqNum) : Prop :=
  e.dest = k.2.1 ∧ e.src = k.1 ∧ AbstractLogManager.fetchOf codec e.msg =
    some (k.1, k.2.2)

noncomputable def fetchCreated
    (codec : Codec.Bytes Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (k : NodeID × NodeID × SeqNum) : Finset Nat :=
  (pendingm.filter (fun e => FetchEv codec e k)).image (fun e => e.created)

def DecEv (codec : Codec.Bytes Message)
    (e : EnumeratedNetwork.MessageEvent) (k : NodeID × SeqNum × Nat ×
        ValueCertificate) : Prop :=
  e.dest = k.1 ∧ AbstractLogManager.decisionOf codec e.msg =
    some (k.2.1, k.2.2.1, k.2.2.2)

noncomputable def decCreated
    (codec : Codec.Bytes Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (k : NodeID × SeqNum × Nat × ValueCertificate) : Finset Nat :=
  (pendingm.filter (fun e => DecEv codec e k)).image (fun e => e.created)

def StabEv (codec : Codec.Bytes Message)
    (e : EnumeratedNetwork.MessageEvent) (k : NodeID × SeqNum) : Prop :=
  e.dest = k.1 ∧ k.2 > 0 ∧
    (AbstractLogManager.stableOf codec e.msg).isSome = true ∧
    (AbstractLogManager.stableOf codec e.msg).get!.1 = k.2

noncomputable def stableCreated
    (codec : Codec.Bytes Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (k : NodeID × SeqNum) : Finset Nat :=
  (pendingm.filter (fun e => StabEv codec e k)).image (fun e => e.created)

noncomputable def ckreachOf
    (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) : NodeID × NodeID × SeqNum → Option Time :=
  Dafny.IMap.ofPred (fun k : NodeID × NodeID × SeqNum =>
      HonestAt st.nodes k.2.1 ∧ (ckCreated codec st.sched.pendingm k).card > 0)
    (fun k => deadlineOf (ckCreated codec st.sched.pendingm k) st.sched.delay)

noncomputable def fetchreachOf
    (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) : NodeID × NodeID × SeqNum → Option Time :=
  Dafny.IMap.ofPred (fun k : NodeID × NodeID × SeqNum =>
      HonestAt st.nodes k.2.1 ∧
          (fetchCreated codec st.sched.pendingm k).card > 0)
    (fun k => deadlineOf (fetchCreated codec st.sched.pendingm k)
        st.sched.delay)

noncomputable def decreachOf
    (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) : NodeID × SeqNum × Nat ×
      ValueCertificate → Option Time :=
  Dafny.IMap.ofPred (fun k : NodeID × SeqNum × Nat × ValueCertificate =>
      HonestAt st.nodes k.1 ∧ (decCreated codec st.sched.pendingm k).card > 0)
    (fun k => deadlineOf (decCreated codec st.sched.pendingm k) st.sched.delay)

noncomputable def stablereachOf
    (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) : NodeID × SeqNum → Option Time :=
  Dafny.IMap.ofPred (fun k : NodeID × SeqNum =>
      HonestAt st.nodes k.1 ∧
          (stableCreated codec st.sched.pendingm k).card > 0)
    (fun k => deadlineOf (stableCreated codec st.sched.pendingm k)
        st.sched.delay)

noncomputable def interpretExtra {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (params : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) : AbstractLogManager.ExtraState Private :=
  { params := interpretParams st.nodes,
    priv := Private.mk st.nodes st.sched.signed,
    clocks := clocksOf st,
    ckreach := ckreachOf codec st,
    fetchreach := fetchreachOf codec st,
    decreach := decreachOf codec st,
    stablereach := stablereachOf codec st,
    ckcast := ckcastOf crypto codec st }

def interpretNodeHelper {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (node : Node) : AbstractLogManager.Node :=
  { fetched := node.fetched,
    ledger := node.ledger,
    scert := node.scert,
    sstate := node.sstate,
    snaps := node.snaps,
    ckvotes := node.ckvotes.mapValues (fun _ recs => votesOf crypto codec recs),
    answered := node.answered,
    awake := node.awake,
    time := node.time,
    sent := node.sent }

def interpretNode {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (params : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (id : NodeID)
    (node : Node) : AbstractLogManager.Node :=
  interpretNodeHelper crypto codec node

noncomputable def nextSt {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) : LogManagerNetwork.State :=
  EnumeratedNetwork.nextState crypto
    addr ((LogManagerImplementation.program (Env := Buffer)
      (LazySig := LazySignature)).handle codec) st tr

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce) :
    AbstractLogManager.ExtraTransition Private :=
  let st' := nextSt crypto addr codec st tr
  { priv := Private.mk st'.nodes st'.sched.signed,
    ckreach := ckreachOf codec st',
    fetchreach := fetchreachOf codec st',
    decreach := decreachOf codec st',
    stablereach := stablereachOf codec st' }

structure Tx where
  dest : NodeID
  msg : Runtime.Message
  sigs : List LazySignature
  deriving DecidableEq, Repr, Inhabited

abbrev TxBuf := Finset Tx

def lift (d : Runtime.Directory.Indexed) (S : TxBuf) : EnumeratedNetwork.Buffer :=
  (S.filter (fun t => t.dest < d.size)).image
    (fun t => ({ dest := d.address! t.dest, msg := t.msg, sigs := t.sigs } :
      EnumeratedNetwork.Transmission))

def stepTime (st : LogManagerNetwork.State) (dest : Nat) : Time :=
  if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0

def voteRaw (codec : Codec.Bytes Message)
    (num : SeqNum) (state : Runtime.Message) : Runtime.Message :=
  codec.enc (.rawCheckpoint (cnum := num) (state := state))

def voteMsg (codec : Codec.Bytes Message)
    (id : NodeID) (num : SeqNum) (state : Runtime.Message) : Runtime.Message :=
  codec.enc (.checkpoint (voter := id) (craw := voteRaw codec num state))

def decMsg (codec : Codec.Bytes Message)
    (num : SeqNum) (d : Nat × ValueCertificate) : Runtime.Message :=
  codec.enc (.decision (num := num) (depoch := d.1)
    (dcert := ProtocolDefinitions.encodeValueCertificate d.2))

def fetchMsg (codec : Codec.Bytes Message)
    (asker : NodeID) (num : SeqNum) : Runtime.Message :=
  codec.enc (.fetch (asker := asker) (num := num))

def timerMeasure (st : LogManagerNetwork.State) (src : NodeID)
    (snode : Node) (base : Nat) : (Nat × Nat) × LogManagerNetwork.Task :=
  CoreTimer.measure st src (snode.params.duration + snode.sent) base

def SelfFetchEv (codec : Codec.Bytes Message) (h : NodeID)
    (e : EnumeratedNetwork.MessageEvent) : Prop :=
  e.dest = h ∧ e.src = h ∧ e.sigs = [] ∧ ∃ b, e.msg = fetchMsg codec h b

noncomputable def hbCreated (codec : Codec.Bytes Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (h : NodeID) : Finset Nat :=
  (pendingm.filter (SelfFetchEv codec h)).image (fun e => e.created)

noncomputable def hbAt (codec : Codec.Bytes Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (h : NodeID) (c : Nat) :
    Finset EnumeratedNetwork.MessageEvent :=
  pendingm.filter (fun e => SelfFetchEv codec h e ∧ e.created = c)

noncomputable def hbPick (codec : Codec.Bytes Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (h : NodeID) (c : Nat) :
    EnumeratedNetwork.MessageEvent :=
  if hx : (hbAt codec pendingm h c).Nonempty then Classical.choose hx else default

def HbActive (st : LogManagerNetwork.State) (h : NodeID) : Prop :=
  st.sched.stable = true ∧ HonestAt st.nodes h ∧ st.nodes[h]!.get!.awake = true

noncomputable def hbMeasure (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) (h : NodeID) :
    (Nat × Nat) × LogManagerNetwork.Task :=
  if ¬ HbActive st h then
    ((0, 0), .stabilizeF)
  else
    let created := hbCreated codec st.sched.pendingm h
    if created.card > 0 then
      if Set_.min_ created < st.sched.time then
        ((0, 1), .messageF (hbPick codec st.sched.pendingm h (Set_.min_ created)))
      else
        ((0, 2), .tickF)
    else
      timerMeasure st h st.nodes[h]!.get! 1

noncomputable def syncMeasure {Private : Type} (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) (A : AbstractLogManager.State Private)
    (x : NodeID) (num : SeqNum) : (Nat × Nat) × LogManagerNetwork.Task :=
  if num ∈ (A.nodes[x]!.get!).ledger.log then hbMeasure codec st x
  else
    let r := LMFetch.fetchMeasure A x (AbstractLogManager.holderL A num) num
    ((8 * (1 + AbstractLogManager.holderL A num) + r.1.1, r.1.2), r.2)

noncomputable def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (params : List (Option CoreAPI.Parameters))
    (task : AbstractLogManager.Task) (st : LogManagerNetwork.State) :
    (Nat × Nat) × LogManagerNetwork.Task :=
  match task with
  | .syncF x num =>
    syncMeasure codec st (ProofBuilder.interpretStateExtra codec params (interpretExtra crypto)
      (interpretNode crypto) st) x num
  | .heartbeatF h => hbMeasure codec st h

structure CkNodeOk (node : Node) : Prop where
  low_le : node.ledger.low ≤ node.ledger.exec
  snaps : ∀ n, n ∈ node.snaps →
    node.ledger.low < n ∧ n ≤ node.ledger.exec ∧ node.params.period > 0 ∧
      n % node.params.period = 0
  answered : ∀ d, d ∈ node.answered →
    0 < (node.answered.get! d).1 ∧ (node.answered.get! d).1 ≤ node.ledger.low

structure NodeInvar (st : LogManagerNetwork.State)
    (node : Node) (id : Nat) : Prop where
  time : node.time ≤ stepTime st id
  size : node.params.size = st.nodes.length
  id : node.params.id = id
  duration : node.params.duration = (interpretParams st.nodes).duration
  capacity : node.params.capacity = (interpretParams st.nodes).capacity
  allotment : node.params.allotment = (interpretParams st.nodes).allotment
  vduration : node.params.vduration = (interpretParams st.nodes).vduration
  leader0 : node.params.leader0 = (interpretParams st.nodes).leader0
  period : node.params.period = (interpretParams st.nodes).period
  window : node.params.window = (interpretParams st.nodes).window
  ck : CkNodeOk node
  issuers : node.params.issuers = (interpretParams st.nodes).issuers
  snaps_ne : ∀ n, n ∈ node.snaps → node.snaps.get! n ≠ ByteArray.empty

def RecordOk (codec : Codec.Bytes Message)
    (verify : Verifier) (size : Nat) (num : SeqNum)
    (r : CheckpointCodec.Record) : Prop :=
  r.src < size ∧
  (match codec.dec r.raw with
    | some (.rawCheckpoint cnum _) => cnum = num
    | _ => False) ∧
  verify r.src r.raw r.sig () = true

def SdigsOk (hash : Runtime.Hasher) (node : Node) : Prop :=
  ∀ n (h : n ∈ node.sdigs), ∃ hs : n ∈ node.snaps,
    node.sdigs.get n h = hash (node.snaps.get n hs)

theorem sdigsOk_iff (hash : Runtime.Hasher) (node : Node) :
    SdigsOk hash node ↔ ∀ n d, node.sdigs.get? n = some d →
      ∃ s, node.snaps.get? n = some s ∧ d = hash s := by
  constructor
  · intro h n d hd
    have hm : n ∈ node.sdigs := by
      rw [Dafny.Map.mem_iff_get?_isSome, hd]; rfl
    obtain ⟨hs, e⟩ := h n hm
    rw [Dafny.Map.get_eq_get? _ _ hm] at hd
    cases hd
    exact ⟨_, Dafny.Map.get_eq_get? _ _ hs, e⟩
  · intro h n hm
    obtain ⟨s, hs, e⟩ := h n _ (Dafny.Map.get_eq_get? _ _ hm)
    have hs' : n ∈ node.snaps := by
      rw [Dafny.Map.mem_iff_get?_isSome, hs]; rfl
    refine ⟨hs', ?_⟩
    rw [Dafny.Map.get_eq_get? _ _ hs'] at hs
    cases hs
    exact e

theorem sdigsOk_of_eq {hash : Runtime.Hasher} {a b : Node}
    (h1 : a.sdigs = b.sdigs) (h2 : a.snaps = b.snaps) (h : SdigsOk hash b) :
    SdigsOk hash a := by
  rw [sdigsOk_iff] at h ⊢
  rw [h1, h2]
  exact h

theorem sdigsOk_insert {hash hash' : Runtime.Hasher} {a : Node} (b : Node)
    (k : SeqNum) (s : Runtime.Message) (hh : hash' = hash)
    (h1 : a.sdigs = b.sdigs.insert k (hash' s))
    (h2 : a.snaps = b.snaps.insert k s) (h : SdigsOk hash b) :
    SdigsOk hash a := by
  rw [sdigsOk_iff] at h ⊢
  rw [h1, h2, hh]
  intro n d hd
  rw [Dafny.Map.get?_insert_eq] at hd ⊢
  split at hd
  · cases hd
    exact ⟨s, by simp_all, rfl⟩
  · rename_i hne
    simp only [hne, ↓reduceIte]
    exact h n d hd

theorem sdigsOk_filter {hash : Runtime.Hasher} {a b : Node}
    (P : SeqNum → Bool) (h1 : a.sdigs = b.sdigs.filter P)
    (h2 : a.snaps = b.snaps.filter P) (h : SdigsOk hash b) :
    SdigsOk hash a := by
  rw [sdigsOk_iff] at h ⊢
  rw [h1, h2]
  intro n d hd
  rw [Dafny.Map.get?_filter] at hd ⊢
  split at hd
  · rename_i hp
    simp only [hp, ↓reduceIte]
    exact h n d hd
  · cases hd

theorem stateDigest_eq {hash : Runtime.Hasher} {node : Node}
    (hs : SdigsOk hash node) (num : SeqNum) (state : Runtime.Message) :
    LogManagerImplementation.stateDigest hash node num state = hash state := by
  unfold LogManagerImplementation.stateDigest
  split
  · rename_i h
    split
    · rename_i he
      obtain ⟨hm, e⟩ := hs num h.1
      rw [e, eq_of_beq he]
    · rfl
  · rfl

def CkAuthAt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : Private)
    (node : Node) : Prop :=
  (∀ n (i : Nat), n ∈ node.ckvotes ∧ i < (node.ckvotes.get! n).length →
    RecordOk codec (verifier crypto priv) node.params.size n
      (node.ckvotes.get! n)[i]!) ∧
  ckCheck crypto codec priv node.ledger.low node.scert = some node.sstate ∧
  SdigsOk crypto.hash node

def NodesCk {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) : Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    CkAuthAt crypto codec (Private.mk st.nodes st.sched.signed)
      st.nodes[id]!.get!

def CkSigned {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) : Prop :=
  (∀ (h : NodeID) (n : SeqNum) (s : Runtime.Message),
    HonestAt st.nodes h ∧ SignedCheckpoint crypto codec st h n s →
      0 < n ∧ n ≤ st.nodes[h]!.get!.ledger.exec ∧
      (n ≤ st.nodes[h]!.get!.ledger.low ∨ n ∈ st.nodes[h]!.get!.snaps) ∧
      (n ∈ st.nodes[h]!.get!.snaps → st.nodes[h]!.get!.snaps.get! n = s)) ∧
  (∀ (h : NodeID) (n : SeqNum) (s s' : Runtime.Message),
    HonestAt st.nodes h ∧ SignedCheckpoint crypto codec st h n s ∧
      SignedCheckpoint crypto codec st h n s' → s = s') ∧
  (∀ (h : NodeID) (n : SeqNum),
    HonestAt st.nodes h ∧ n ∈ st.nodes[h]!.get!.snaps →
      SignedCheckpoint crypto codec st h n (st.nodes[h]!.get!.snaps.get! n))

def NodesInvar (st : LogManagerNetwork.State) : Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    NodeInvar st st.nodes[id]!.get! id

def NetInvar (st : LogManagerNetwork.State) : Prop :=
  (∀ id, id ∈ st.sched.donet → st.sched.donet.get! id ≤ st.sched.time) ∧
  (∀ e, e ∈ st.sched.pendingm → e.created ≤ st.sched.time) ∧
  (∀ e (i : Nat), e ∈ st.sched.pendingm ∧ i < e.sigs.length →
    EnumeratedNetwork.Envelope.mk e.src e.sigs[i]! ∈ st.sched.signed)

def SignedInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) : Prop :=
  ∀ env, env ∈ st.sched.signed ∧ env.src < st.nodes.length ∧
      st.nodes[env.src]!.isSome = true →
    ∃ n s, env.msg = voteRaw codec n (crypto.hash s) ∧ s ≠ ByteArray.empty

def PendInvar (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) : Prop :=
  (∀ e, e ∈ st.sched.pendingm ∧ e.dest < st.nodes.length →
    st.sched.time ≤ e.created + st.sched.delay + 1) ∧
  (∀ e, e ∈ st.sched.pendingm → HonestAt st.nodes e.src) ∧
  (∀ e, e ∈ st.sched.pendingm ∧ (voteKeyOf codec e.msg).isSome = true →
    (voteKeyOf codec e.msg).get!.1 = e.src ∧
    (match codec.dec e.msg with
      | some (.checkpoint _ craw) => e.sigs = [craw]
      | _ => False) ∧
    e.src < st.nodes.length ∧ st.nodes[e.src]!.isSome = true ∧
    st.nodes[e.src]!.get!.params.period > 0 ∧
    (voteKeyOf codec e.msg).get!.2 % st.nodes[e.src]!.get!.params.period = 0)

def StableInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : LogManagerNetwork.State) : Prop :=
  ∀ e, e ∈ st.sched.pendingm ∧
      (AbstractLogManager.stableOf codec e.msg).isSome = true ∧
      (AbstractLogManager.stableOf codec e.msg).get!.1 > 0 →
    ∃ v, ckCheck crypto codec (Private.mk st.nodes st.sched.signed)
        (AbstractLogManager.stableOf codec e.msg).get!.1
        (AbstractLogManager.stableOf codec e.msg).get!.2.1 = some v ∧
      ((AbstractLogManager.stableOf codec e.msg).get!.2.2 = v ∨
        ((AbstractLogManager.stableOf codec e.msg).get!.2.2 = ByteArray.empty ∧
          (HonestAt st.nodes e.dest →
            ∃ s, SignedCk crypto codec st.sched.signed e.dest
              (AbstractLogManager.stableOf codec e.msg).get!.1 s)))

abbrev NodesAtDir {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (st : LogManagerNetwork.State) : Prop :=
  EnumeratedNetwork.NodesAtDirectory
    (fun n : Node => n.params.dir) crypto addr st

structure InvarHelper {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes Message)
    (params : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) : Prop where
  nodes : NodesInvar st
  net : NetInvar st
  signed : SignedInvar crypto codec st
  ck : NodesCk crypto codec st
  quorum : Quorum.supermajority st.nodes.length
    (Partition.count (AbstractCore.seqHonest st.nodes)) = true
  dir : NodesAtDir crypto addr st
  pend : Codec.Invertible codec → PendInvar codec st ∧ CkSigned crypto codec st ∧
      StableInvar crypto codec st

def Invar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes Message)
    (params : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) : Prop :=
  InvarHelper crypto addr codec params st

abbrev Route (Nonce : Type) := ProofBuilder.Route
  CoreAPI.Parameters Node
  (AbstractLogManager.ExtraState Private)
    (AbstractLogManager.ExtraTransition Private)
  AbstractLogManager.Node Message
    LogManagerAPI.Context Nonce
  AbstractLogManager.Task (Nat × Nat)

noncomputable def refinement {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) : Route Nonce :=
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra crypto,
    refn := interpretNode crypto,
    reftr := fun _ => interpretTransition crypto addr,
    measure := measure_,
    Invar := Invar crypto addr }

theorem ckCheck_iff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : Private) {num : SeqNum}
    {cert s : Runtime.Message} (hnum : 0 < num) :
    ckCheck crypto codec priv num cert = some s ↔
      LogManagerImplementation.checkStable codec
        (EnumeratedNetwork.nodeVerify crypto
          (EnumeratedNetwork.honestNodes priv.nodes) priv.signed)
        priv.nodes.length num cert () = some (crypto.hash s) := by
  unfold ckCheck
  rw [if_neg (Nat.pos_iff_ne_zero.mp hnum)]
  cases LogManagerImplementation.checkStable codec
      (EnumeratedNetwork.nodeVerify crypto
        (EnumeratedNetwork.honestNodes priv.nodes) priv.signed)
      priv.nodes.length num cert () with
  | none => simp
  | some d =>
    simp only [Option.bind_some, Option.some.injEq]
    constructor
    · intro h
      split at h
      · rename_i hg
        cases h
        exact hg.symm
      · cases h
    · intro h
      subst h
      rw [crypto.unhash_hash, if_pos rfl]

theorem ckCheck_isSome_iff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : Private) {num : SeqNum}
    {cert : Runtime.Message} (hnum : 0 < num) :
    (ckCheck crypto codec priv num cert).isSome = true ↔
      ∃ s, LogManagerImplementation.checkStable codec
        (EnumeratedNetwork.nodeVerify crypto
          (EnumeratedNetwork.honestNodes priv.nodes) priv.signed)
        priv.nodes.length num cert () = some (crypto.hash s) := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun s => ckCheck_iff crypto codec priv hnum

theorem voteRaw_hash_inj {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (hinv : Codec.Invertible codec)
    {n n' : SeqNum} {s s' : Runtime.Message}
    (h : voteRaw codec n (crypto.hash s) = voteRaw codec n' (crypto.hash s')) :
    n = n' ∧ s = s' := by
  have hd : ∀ x : Message, codec.dec (codec.enc x) = some x := fun x => by
    simpa [Codec.invertibleFor] using hinv x
  have := congrArg codec.dec h
  simp only [voteRaw, hd, Option.some.injEq,
    LogManagerAPI.Message.rawCheckpoint.injEq] at this
  exact ⟨this.1, crypto.hash_injective this.2⟩

theorem signedCk_unique {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (hinv : Codec.Invertible codec)
    {num : SeqNum} {s s' : Runtime.Message}
    (h : codec.enc (.rawCheckpoint (cnum := num) (state := crypto.hash s)) =
      codec.enc (.rawCheckpoint (cnum := num) (state := crypto.hash s'))) :
    s = s' :=
  (voteRaw_hash_inj crypto codec hinv h).2

theorem certDigest_eq (codec : Codec.Bytes Message) (verify : Verifier)
    (size : NodeID) {low : SeqNum} {scert d : Runtime.Message} (hl : 0 < low)
    (h : LogManagerImplementation.checkStable codec verify size low scert () =
      some d) :
    LogManagerImplementation.certDigest codec size scert = d := by
  unfold LogManagerImplementation.checkStable at h
  rw [if_neg (Nat.pos_iff_ne_zero.mp hl)] at h
  unfold LogManagerImplementation.certDigest
  cases hr : CheckpointCodec.decodeRecords scert with
  | none => simp [hr, RuntimeLibrary.futureNone] at h
  | some recs =>
    simp only [hr] at h ⊢
    split at h
    · simp [RuntimeLibrary.futureNone] at h
    · cases ha : CheckpointCodec.agreed size recs 0 with
      | none => simp [ha] at h
      | some raw =>
        simp only [ha, Option.isSome_some, Bool.true_and, Option.get!_some]
          at h ⊢
        split at h
        · exact Option.some.inj h
        · cases h

def resolveStateH (codec : Codec.Bytes Message) (hash : Runtime.Hasher)
    (node : Node) (num : SeqNum) (d : Runtime.Message) :
    Option Runtime.Message :=
  if num == node.ledger.low &&
      LogManagerImplementation.certDigest codec node.params.size node.scert ==
        d then
    some node.sstate
  else if h : num ∈ node.snaps then
    let st := node.snaps.get num h
    if hash st == d then some st else none
  else
    none

theorem resolveState_eq (codec : Codec.Bytes Message) {hash : Runtime.Hasher}
    {node : Node} (hs : SdigsOk hash node) (num : SeqNum)
    (d : Runtime.Message) :
    LogManagerImplementation.resolveState codec hash node num d =
      resolveStateH codec hash node num d := by
  unfold LogManagerImplementation.resolveState resolveStateH
  by_cases hm : num ∈ node.snaps
  · simp only [dif_pos hm]
    by_cases hd : num ∈ node.sdigs
    · obtain ⟨hm', e⟩ := hs num hd
      simp only [dif_pos hd, e]
    · simp only [dif_neg hd]
  · simp only [dif_neg hm]

theorem resolve_iff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : Private) (node : Node)
    (hck : CkNodeOk node) (hsize : node.params.size = priv.nodes.length)
    (hst : ckCheck crypto codec priv node.ledger.low node.scert =
      some node.sstate) (hsd : SdigsOk crypto.hash node)
    {num : SeqNum} (hnum : 0 < num) {s st : Runtime.Message} :
    LogManagerImplementation.resolveState codec crypto.hash node num
        (crypto.hash s) = some st ↔
      AbstractLogManager.HeldState (interpretNodeHelper crypto codec node)
        num s ∧ st = s := by
  have hinj : ∀ a b, crypto.hash a = crypto.hash b ↔ a = b :=
    fun a b => ⟨crypto.hash_injective, fun e => e ▸ rfl⟩
  show _ ↔ ((num = node.ledger.low ∧ s = node.sstate) ∨
    (∃ h : num ∈ node.snaps, node.snaps.get num h = s)) ∧ st = s
  rw [resolveState_eq codec hsd]
  unfold resolveStateH
  by_cases hlow : num = node.ledger.low
  · subst hlow
    have hcs := (ckCheck_iff crypto codec priv hnum).1 hst
    have hcd := certDigest_eq codec _ _ hnum hcs
    rw [hsize, hcd]
    have hns : node.ledger.low ∉ node.snaps := fun hm =>
      Nat.lt_irrefl _ (hck.snaps _ hm).1
    by_cases hs : s = node.sstate
    · subst hs
      simp [eq_comm]
    · have hne : ¬ crypto.hash node.sstate = crypto.hash s := fun e =>
        hs (crypto.hash_injective e).symm
      rw [if_neg (by simpa using hne), dif_neg hns]
      simp only [reduceCtorEq, false_iff, not_and]
      rintro (⟨_, e⟩ | ⟨hm, _⟩)
      · exact absurd e hs
      · exact absurd hm hns
  · rw [if_neg (by simp [hlow])]
    by_cases hm : num ∈ node.snaps
    · rw [dif_pos hm]
      by_cases e : node.snaps.get num hm = s
      · rw [if_pos (by simp [e])]
        constructor
        · intro h
          cases h
          exact ⟨Or.inr ⟨hm, e⟩, e⟩
        · rintro ⟨_, rfl⟩
          rw [e]
      · rw [if_neg (by simpa [hinj] using e)]
        simp only [reduceCtorEq, false_iff, not_and]
        rintro (⟨e', _⟩ | ⟨_, e'⟩)
        · exact absurd e' hlow
        · exact absurd e' e
    · rw [dif_neg hm]
      simp only [reduceCtorEq, false_iff, not_and]
      rintro (⟨e', _⟩ | ⟨hm', _⟩)
      · exact absurd e' hlow
      · exact absurd hm' hm

end LogManagerRemoveNetwork
