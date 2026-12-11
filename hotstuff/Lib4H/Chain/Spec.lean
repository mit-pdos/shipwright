import Lib4.Pbft3.ParamsQuorum
import Lib4H.HotStuff.ChainAPI
import Lib4H.HotStuff.HotStuffViewAPI
import Framework.Pbftaux.Spec.SpecLibrary
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractChain

variable {Private T CNode Message Nonce Prefix : Type}

abbrev Parameters := ChainAPI.PublicParameters

abbrev Block := HotStuffBlock.Block

abbrev QC := ValueCertificate × ViewValue

def leader (params : Parameters) (size : NodeID) (w : View) : NodeID :=
  ProtocolDefinitions.leader (leader0 := params.leader0) (size := size)
    (view := w)

def blockOf (val : ViewValue) : Option Block :=
  HotStuffBlock.blockOfValue val

def ParentOk (certified : View → Option Block) (w : View) (b : Block) : Prop :=
  match b.parentView with
  | none => b.height = 0
  | some p => p < w ∧ ∃ pb, certified p = some pb ∧ b.height = pb.height + 1

inductive Extends (c : View → Option Block) : View → Block → View → Prop where
  | refl (u : View) (b : Block) : Extends c u b u
  | parent (u : View) (b : Block) (p : View) (pb : Block) (v : View) :
      b.parentView = some p → c p = some pb → Extends c p pb v →
      Extends c u b v

def ChainWellFormed (c : View → Option Block) : Prop :=
  ∀ w b, c w = some b → ParentOk c w b

def CommitsExtended (c : View → Option Block) (committed : View → Bool) :
    Prop :=
  ∀ v u b, committed v = true → v ≤ u → c u = some b → Extends c u b v

def CommitChain (c : View → Option Block) (committed : View → Bool) : Prop :=
  ∀ v u b, committed v = true → committed u = true → v ≤ u →
    c u = some b → Extends c u b v

def MajoritiesCertified (c : View → Option Block)
    (precommitted committed : View → Bool) : Prop :=
  ∀ w, (precommitted w = true ∨ committed w = true) → (c w).isSome = true

def setAt (c : View → Option Block) (w : View) (b : Block) :
    View → Option Block :=
  fun u => if u = w then some b else c u

def addCerts (c certify : View → Option Block) : View → Option Block :=
  fun u => (c u).or (certify u)

def CertifyOk (c' : View → Option Block) (committed : View → Bool) : Prop :=
  ChainWellFormed c' ∧ CommitsExtended c' committed

def CommitOk (c : View → Option Block) (w : View) : Prop :=
  (c w).isSome = true ∧ ∀ u b, w ≤ u → c u = some b → Extends c u b w

structure ViewNode where
  start : Time
  entry : Option ViewProof
  accepted : Option Block
  voted : Bool
  prepared : Option QC
  locked : Option QC
  commit : Option QC
  left : Bool
  payload : Option QC
  changed : Bool := false
  vote : Option ViewProof := none
  deriving DecidableEq, Repr, Inhabited

def initViewNode : ViewNode :=
  { start := 0, entry := none, accepted := none, voted := false,
    prepared := none, locked := none, commit := none, left := false,
    payload := none, changed := false, vote := none }

structure Node where
  time : Time
  views : View → ViewNode
  deriving Inhabited

def initNode : Node :=
  { time := 0, views := fun _ => initViewNode }

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  send : View → Option (ViewValue × Option ViewProof)
  certified : View → Option Block
  precommitted : View → Bool
  committed : View → Bool
  committing : View → Bool

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure PrivateCall (Private : Type) where
  msgView : Runtime.Message → Option View
  checkAny : Private → ValueCertificate → Option ViewValue
  checkPrepare : Private → ValueCertificate → Option ViewValue
  checkPrecommit : Private → ValueCertificate → Option ViewValue
  checkCommit : Private → ValueCertificate → Option ViewValue
  checkEntry : Private → View → ViewProof → Bool
  highQCOf : Private → View → ViewProof → Option (Option QC)
  proposal : View → PreprepareAPI.UnsealQ → Private → NodeID →
    Runtime.Message → List Signature → Option ViewProof
  vproof : View → PreprepareAPI.UnsealQ → Private → NodeID →
    Runtime.Message → List Signature → Option ViewProof
  pproof : View → PreprepareAPI.UnsealQ → Private → NodeID →
    Runtime.Message → List Signature → Option ViewProof
  prepare : View → PreprepareAPI.UnsealQ → Private → NodeID →
    Runtime.Message → List Signature → Option QC
  precommit : View → PreprepareAPI.UnsealQ → Private → NodeID →
    Runtime.Message → List Signature → Option QC
  commit : View → PreprepareAPI.UnsealQ → Private → NodeID →
    Runtime.Message → List Signature → Option QC
  entry : View → Private → NodeID → Runtime.Message → List Signature →
    Option ViewProof
  viewChange : View → PreprepareAPI.UnsealQ → Private → NodeID →
    Runtime.Message → List Signature → Bool

def msgViewOf (pcall : PrivateCall Private) (evt : Event) : Option View :=
  match evt with
  | .message msg _ => pcall.msgView msg
  | _ => none

def extendsHighQC (w : View) (b : Block) (highQC : Option ValueCertificate) :
    Bool :=
  match highQC with
  | none => b.parentView.isNone && b.height = 0
  | some c => decide (c.view < w) && b.parentView = some c.view

def parentOkAt (pcall : PrivateCall Private) (priv : Private) (b : Block)
    (highQC : Option ValueCertificate) : Bool :=
  match highQC with
  | none => true
  | some c =>
    match pcall.checkAny priv c with
    | none => false
    | some v =>
      match blockOf v with
      | none => false
      | some parent => b.height = parent.height + 1

def unsealAt (pcall : PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (w : View) : PreprepareAPI.UnsealQ :=
  fun (pay : ViewProof) =>
    match HotStuffBlock.decodeProposal pay with
    | none => RuntimeLibrary.futureNone
    | some p =>
      let b := p.block
      if !extendsHighQC w b p.highQC then
        RuntimeLibrary.futureNone
      else
        match b.request with
        | none => RuntimeLibrary.futureNone
        | some rq =>
          fun () =>
            if pcall.checkEntry priv w p.entry &&
                RuntimeLibrary.futureOptionBool (r.checkRequest rq) () &&
                parentOkAt pcall priv b p.highQC then
              some (some (HotStuffBlock.encodeBlock b), p.highQC)
            else
              none

def mayVoteAt (r : ChainAPI.Reads) (pay : ViewProof) : Bool :=
  match HotStuffBlock.decodeProposal pay with
  | some p => HotStuffBlock.mayVote (r.lockedQC ()) p.highQC
  | none => false

def leftAt (r : ChainAPI.Reads) (w : View) : Bool :=
  decide (r.curView () > w)

def proposalBlock (pay : ViewProof) : Option Block :=
  (HotStuffBlock.decodeProposal pay).map (·.block)

def NotStopped (vn : ViewNode) (r : ChainAPI.Reads) (w : View) : Prop :=
  ¬ vn.left = true ∧ ¬ leftAt r w = true

def acceptPay (pcall : PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View) :
    Option ViewProof :=
  match evt with
  | .message msg sigs =>
    if pcall.msgView msg = some w then
      match pcall.proposal w (unsealAt pcall priv r w) priv id msg sigs with
      | some pay =>
        if (unsealAt pcall priv r w pay ()).isSome then some pay else none
      | none => none
    else none
  | _ => none

def votePay (pcall : PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View) :
    Option ViewProof :=
  match evt with
  | .message msg sigs =>
    if pcall.msgView msg = some w then
      match pcall.pproof w (unsealAt pcall priv r w) priv id msg sigs with
      | some pay =>
        if (unsealAt pcall priv r w pay ()).isSome then some pay else none
      | none => none
    else none
  | _ => none

def phaseCert (pcall : PrivateCall Private)
    (f : View → PreprepareAPI.UnsealQ → Private → NodeID → Runtime.Message →
      List Signature → Option QC)
    (check : Private → ValueCertificate → Option ViewValue) (priv : Private)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View) : Option QC :=
  match evt with
  | .message msg sigs =>
    if pcall.msgView msg = some w then
      match f w (unsealAt pcall priv r w) priv id msg sigs with
      | some qc =>
        if check priv { qc.1 with view := w } = some qc.2 then
          some ({ qc.1 with view := w }, qc.2)
        else none
      | none => none
    else none
  | _ => none

def AcceptStep (pcall : PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (vn : ViewNode) (id : NodeID) (evt : Event)
    (w : View) : Prop :=
  vn.accepted = none ∧ (acceptPay pcall priv r id evt w).isSome = true

def CarriesProposal (pcall : PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View) : Bool :=
  match evt with
  | .message msg sigs =>
    match pcall.vproof w (unsealAt pcall priv r w) priv id msg sigs with
    | some p => (unsealAt pcall priv r w p ()).isSome
    | none => false
  | _ => false

def AdoptStep (pcall : PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (vn : ViewNode) (id : NodeID) (evt : Event)
    (w : View) : Prop :=
  AcceptStep pcall priv r vn id evt w ∧
  (NotStopped vn r w ∨ CarriesProposal pcall priv r id evt w = true)

def PrepareStep (pcall : PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (vn : ViewNode) (id : NodeID) (evt : Event)
    (w : View) : Prop :=
  vn.prepared = none ∧
  (phaseCert pcall pcall.prepare pcall.checkPrepare priv r id evt w).isSome =
    true

noncomputable def commitCert (pcall : PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View) : Option QC :=
  match evt with
  | .message msg sigs =>
    if pcall.msgView msg = some w then
      match pcall.commit w (unsealAt pcall priv r w) priv id msg sigs with
      | some qc =>
        if ∃ c : ValueCertificate, c.view = w ∧ pcall.checkCommit priv c = some qc.2
        then some ({ qc.1 with view := w }, qc.2) else none
      | none => none
    else none
  | _ => none

def ViewProofUnseals (pcall : PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (vn : ViewNode) (id : NodeID) (evt : Event)
    (w : View) : Prop :=
  match evt with
  | .message msg sigs =>
    vn.accepted = none →
      ∃ p, pcall.vproof w (unsealAt pcall priv r w) priv id msg sigs = some p ∧
        (unsealAt pcall priv r w p ()).isSome = true
  | _ => False

def CommitStep (pcall : PrivateCall Private) (extra : ExtraState Private)
    (r : ChainAPI.Reads) (vn : ViewNode) (id : NodeID) (evt : Event)
    (w : View) : Prop :=
  vn.commit = none ∧ extra.committed w = true ∧
  (∃ qc, commitCert pcall extra.priv r id evt w = some qc ∧
    blockOf qc.2 = extra.certified w ∧ (blockOf qc.2).isSome = true) ∧
  ViewProofUnseals pcall extra.priv r vn id evt w

def ViewChangeStep (pcall : PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View) : Prop :=
  match evt with
  | .message msg sigs =>
    pcall.msgView msg = some w ∧
    pcall.viewChange w (unsealAt pcall priv r w) priv id msg sigs = true
  | _ => False

def PrecommitStep (pcall : PrivateCall Private) (extra : ExtraState Private)
    (r : ChainAPI.Reads) (vn : ViewNode) (id : NodeID) (evt : Event)
    (w : View) : Prop :=
  vn.locked = none ∧ ¬ CommitStep pcall extra r vn id evt w ∧
  ¬ ViewChangeStep pcall extra.priv r id evt w ∧
  extra.precommitted w = true ∧
  ∃ qc, phaseCert pcall pcall.precommit pcall.checkPrecommit
      extra.priv r id evt w = some qc ∧
    (extra.send w).map (·.1) = some qc.2

def voteEntry (pcall : PrivateCall Private) (priv : Private) (id : NodeID)
    (evt : Event) (w : View) : Option ViewProof :=
  match evt with
  | .message msg sigs =>
    if pcall.msgView msg = some w then
      match pcall.entry w priv id msg sigs with
      | some p => if pcall.checkEntry priv w p then some p else none
      | none => none
    else none
  | _ => none

def EntryVoteStep (pcall : PrivateCall Private) (priv : Private)
    (id : NodeID) (evt : Event) (w : View) : Prop :=
  (voteEntry pcall priv id evt w).isSome = true

def EntryReport (pcall : PrivateCall Private) (extra : ExtraState Private)
    (r : ChainAPI.Reads) (node : Node) (id : NodeID) (evt : Event) (u : View) :
    Prop :=
  (1 ≤ u ∧ CommitStep pcall extra r (node.views (u-1)) id evt (u-1)) ∨
  (1 ≤ u ∧ ViewChangeStep pcall extra.priv r id evt (u-1)) ∨
  AcceptStep pcall extra.priv r (node.views u) id evt u ∨
  EntryVoteStep pcall extra.priv id evt u

structure ExtraTransition (Private : Type) where
  priv : Private
  msend : Option ViewProof
  certify : View → Option Block
  precommitted : Bool
  committed : Bool
  accept : Bool
  voted : View → Bool
  prepared : Bool
  locked : Bool
  enter : Bool
  leave : View → Bool
  committing : View → Bool
  changed : View → Bool := fun _ => false

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition Private)

def SeesInterrupt (pcall : PrivateCall Private) (ctx : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (w : View) : Prop :=
  match l with
  | .interrupt => w = ctx.curView ()
  | .message _ _ msg _ =>
    match pcall.msgView msg with
    | some v => w ≠ v ∧ (w = v + 1 ∨ w = ctx.curView ())
    | none => False
  | .timeout _ => False

def ReachesView (pcall : PrivateCall Private) (ctx : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (w : View) : Prop :=
  match l with
  | .timeout _ => True
  | .interrupt => SeesInterrupt pcall ctx l w
  | .message _ _ msg _ =>
    pcall.msgView msg = some w ∨ SeesInterrupt pcall ctx l w

def VoteStep (pcall : PrivateCall Private) (ctx : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (vn : ViewNode) (w : View) :
    Prop :=
  ReachesView pcall ctx l w ∧ ¬ vn.voted = true ∧ NotStopped vn ctx.toReads w

def interruptEntry (i : ChainAPI.InterruptR) (w : View) : Option ViewProof :=
  match i with
  | .propose w' _ _ entry => if w' = w then some entry else none
  | .wake w' entry => if w' = w then some entry else none
  | .noop => none

def ProposeSeen (pcall : PrivateCall Private) (priv : Private) (vn : ViewNode)
    (id : NodeID) (ctx : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (evt : Event) (w : View) :
    Prop :=
  SeesInterrupt pcall ctx l w ∨
  (vn.entry.isNone = true ∧ EntryVoteStep pcall priv id evt w)

def HonestProposal (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (w : View) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    dest = leader st.extra.params st.nodes.length w ∧
    (∃ node, HonestNode st.nodes dest node) ∧
    (∀ node, HonestNode st.nodes dest node →
      ProposeSeen pcall st.extra.priv (node.views w) dest ctx l
        (EnumeratedNetwork.transitionEvent crypto tr.base) w) ∧
    (match ctx.interrupt () with
     | .propose w' _ _ _ => w' = w
     | _ => False)
  | .global _ => False

def proposeSend (i : ChainAPI.InterruptR) :
    Option (ViewValue × Option ViewProof) :=
  match i with
  | .propose _ b qc entry =>
    some (some (HotStuffBlock.encodeBlock b),
      some (HotStuffBlock.encodeProposal
        { block := b, highQC := qc, entry := entry }))
  | _ => none

noncomputable def ownProposal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (priv : Private) (vn : ViewNode)
    (tr : Transition Private Nonce) (w : View) : Option Block :=
  match tr.base with
  | .local_ id ctx l =>
    if ProposeSeen pcall priv vn id ctx l
        (EnumeratedNetwork.transitionEvent crypto tr.base) w then
      match ctx.interrupt () with
      | .propose w' b _ _ => if w' = w then some b else none
      | _ => none
    else none
  | .global _ => none

noncomputable def nextViewNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) (time : Time)
    (tr : Transition Private Nonce) (w : View) (vn : ViewNode) : ViewNode :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .global _ => vn
  | .local_ id ctx l =>
    let r := ctx.toReads
    let priv := st.extra.priv
    let pay := acceptPay pcall priv r id evt w
    let accepted' : Option Block :=
      if vn.accepted.isSome then vn.accepted
      else match ownProposal pcall crypto priv vn tr w with
        | some b => some b
        | none =>
          if AdoptStep pcall priv r vn id evt w then pay.bind proposalBlock
          else vn.accepted
    let entry' : Option ViewProof :=
      if vn.entry.isSome then vn.entry
      else if SeesInterrupt pcall ctx l w then
        interruptEntry (ctx.interrupt ()) w
      else if vn.accepted.isNone ∧
          (pay.bind fun p => (HotStuffBlock.decodeProposal p).map (·.entry)).isSome
          then
        pay.bind fun p => (HotStuffBlock.decodeProposal p).map (·.entry)
      else if EntryVoteStep pcall priv id evt w then
        voteEntry pcall priv id evt w
      else vn.entry
    let start' := if vn.entry.isNone ∧ entry'.isSome then time else vn.start
    let voted' := vn.voted ||
      decide (VoteStep pcall ctx l vn w ∧ accepted'.isSome ∧
        (votePay pcall priv r id evt w).isSome ∧ tr.abs.voted w = true)
    let vote' := if ¬ vn.voted = true ∧ voted' = true then
      votePay pcall priv r id evt w else vn.vote
    let prepared' :=
      if PrepareStep pcall priv r vn id evt w ∧ tr.abs.prepared = true then
        phaseCert pcall pcall.prepare pcall.checkPrepare priv r id evt w
      else vn.prepared
    let locked' :=
      if PrecommitStep pcall st.extra r vn id evt w ∧ accepted'.isSome then
        phaseCert pcall pcall.precommit pcall.checkPrecommit priv r id evt w
      else vn.locked
    let commit' :=
      if CommitStep pcall st.extra r vn id evt w then
        commitCert pcall priv r id evt w
      else vn.commit
    let cast := ¬ vn.left = true ∧ entry'.isSome = true ∧
      (match l with
       | .timeout _ => True
       | .message .. => msgViewOf pcall evt = some w
       | .interrupt => False) ∧ tr.abs.leave w = true
    { start := start', entry := entry', accepted := accepted',
      voted := voted', prepared := prepared', locked := locked',
      commit := commit', left := vn.left || decide cast,
      payload := if cast then ctx.prepareQC () else vn.payload,
      changed := vn.changed ||
        decide (ViewChangeStep pcall priv r id evt w ∧ tr.abs.changed w = true),
      vote := vote' }

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) (node : Node)
    (tr : Transition Private Nonce) : Node :=
  match tr.base with
  | .global _ => node
  | .local_ _ _ l =>
    let time' := match l with
      | .timeout ltime =>
        if ltime ≤ st.time then max ltime node.time else node.time
      | _ => node.time
    { time := time',
      views := fun w => nextViewNode pcall crypto st node.time tr w
        (node.views w) }

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (id : NodeID) (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest ∧ id < st.nodes.length then
      nextNodeLocal pcall crypto st node tr
    else
      node
  | .global _ => node

def CheckMonotonic (pcall : PrivateCall Private) (priv priv' : Private) :
    Prop :=
  (∀ c, (pcall.checkAny priv c).isSome = true →
    pcall.checkAny priv' c = pcall.checkAny priv c) ∧
  (∀ c, (pcall.checkPrepare priv c).isSome = true →
    pcall.checkPrepare priv' c = pcall.checkPrepare priv c) ∧
  (∀ c, (pcall.checkPrecommit priv c).isSome = true →
    pcall.checkPrecommit priv' c = pcall.checkPrecommit priv c) ∧
  (∀ c, (pcall.checkCommit priv c).isSome = true →
    pcall.checkCommit priv' c = pcall.checkCommit priv c) ∧
  (∀ w p, pcall.checkEntry priv w p = true → pcall.checkEntry priv' w p = true)
  ∧ (∀ w p, (pcall.highQCOf priv w p).isSome = true →
    pcall.highQCOf priv' w p = pcall.highQCOf priv w p)

def MaliciousProposal (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) (w : View) : Prop :=
  match tr.base with
  | .local_ _ ctx (.message _ _ msg _) =>
    pcall.msgView msg = some w ∧
    ¬ (∃ node, HonestNode st.nodes
      (leader st.extra.params st.nodes.length w) node) ∧
    ∃ pay, tr.abs.msend = some pay ∧
      (unsealAt pcall st.extra.priv ctx.toReads w pay ()).isSome = true
  | _ => False

noncomputable def nextSend (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (w : View) :
    Option (ViewValue × Option ViewProof) :=
  if (st.extra.send w).isSome then st.extra.send w
  else
    match tr.base with
    | .local_ _ ctx _ =>
      if HonestProposal pcall crypto st tr w then proposeSend (ctx.interrupt ())
      else if MaliciousProposal pcall st tr w then
        match tr.abs.msend with
        | some pay =>
          (unsealAt pcall st.extra.priv ctx.toReads w pay ()).map
            fun x => (x.1, none)
        | none => none
      else none
    | .global _ => none

def CertifyRequestsOk (certified : View → Option Block)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ => ∀ u b rq, certified u = none →
      tr.abs.certify u = some b → b.request = some rq →
      (ctx.toReads.checkRequest rq ()).isSome = true
  | .global _ => False

def SendCertified (send : View → Option (ViewValue × Option ViewProof))
    (certified : View → Option Block) (u : View) : Prop :=
  ∀ c, certified u = some c →
    ∃ val pf?, send u = some (val, pf?) ∧ blockOf val = some c

def CertifyVotedOk (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce)
    (c' : View → Option Block) : Prop :=
  ∀ u b, st.extra.certified u = none → c' u = some b →
    ∃ id node pay, HonestNode st.nodes id node ∧
      ((nextNode pcall crypto st tr id node).views u).voted = true ∧
      ((nextNode pcall crypto st tr id node).views u).vote = some pay ∧
      proposalBlock pay = some b

def CoversFrom (node : Node) (w : View) : Prop :=
  ((node.views w).prepared).isSome = true ∧
    ∀ x, w ≤ x → (node.views x).left = true →
      ∃ q, (node.views x).payload = some q ∧ w ≤ q.1.view

def PrecommitVotersOk (nodes : List (Option Node)) (w : View) : Prop :=
  Quorum.majority (Partition.count (EnumeratedNetwork.honestNodes nodes))
    (Partition.count (Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
      nodes[i].isSome && decide (CoversFrom nodes[i].get! w)))) = true

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) : ExtraState Private :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let ex := st.extra
  let send' := fun w => nextSend pcall crypto st tr w
  let c'' := addCerts ex.certified tr.abs.certify
  let certified' : View → Option Block :=
    if CertifyRequestsOk ex.certified tr ∧
        CertifyOk c'' ex.committed ∧
        CertifyVotedOk pcall crypto st tr c'' then c''
    else ex.certified
  let precommitted' : View → Bool := fun u =>
    ex.precommitted u ||
      decide (msgViewOf pcall evt = some u ∧ tr.abs.precommitted = true ∧
        (certified' u).isSome = true ∧ SendCertified send' certified' u ∧
        PrecommitVotersOk (ProofBuilder.nextNodes (nextNode pcall crypto) st tr) u)
  let committed' : View → Bool := fun u =>
    ex.committed u ||
      decide (msgViewOf pcall evt = some u ∧ tr.abs.committed = true ∧
        CommitOk certified' u ∧ precommitted' u = true)
  let priv' := if CheckMonotonic pcall ex.priv tr.abs.priv then tr.abs.priv
    else ex.priv
  { ex with priv := priv', send := send', certified := certified',
            precommitted := precommitted', committed := committed',
            committing := fun u => tr.abs.committing u }

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun _ => nextExtra pcall crypto st tr) st.extra

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = initNode

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def InitMsgViewDecodes
    (pcall : Codec.Bytes Message → PrivateCall Private) : Prop :=
  ∀ codec msg w, (pcall codec).msgView msg = some w →
    ∃ m, codec.dec msg = some m

class MsgKey (Message : Type) where
  key : Message → View

instance {M : Type} : MsgKey (View × M) := ⟨Prod.fst⟩

def InitMsgViewExact [MsgKey Message]
    (pcall : Codec.Bytes Message → PrivateCall Private) : Prop :=
  ∀ codec msg m, codec.dec msg = some m →
    (pcall codec).msgView msg = some (MsgKey.key m)

def Init [MsgKey Message] (pcall : Codec.Bytes Message → PrivateCall Private)
    (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  0 < Partition.count (seqHonest st.nodes) ∧
  (∀ w, (st.extra.send w).isNone = true) ∧
  (∀ w, (st.extra.certified w).isNone = true) ∧
  (∀ w, st.extra.precommitted w = false) ∧
  (∀ w, st.extra.committed w = false) ∧
  (∀ w, st.extra.committing w = false) ∧
  InitMsgViewDecodes pcall ∧ InitMsgViewExact pcall

def synchronizationTolerance (delay : Time) : Time :=
  delay + delay + delay + delay + 1 + 1 + 1 + 1

def delayLowerBound (delay : Time) : Time :=
  (delay + 3 * (3 * delay + 4)) + synchronizationTolerance delay + 1

def DelayOk (delay : Time) (duration : Time) : Prop :=
  delayLowerBound delay < duration

def committingTimer (delay : Time) : Time :=
  delayLowerBound delay

def AllCommittedAt (nodes : List (Option Node)) (w : View) : Prop :=
  ∀ id node, HonestNode nodes id node → ((node.views w).commit).isSome = true

def NodeTickOk (st : State Private) (id : NodeID) : Prop :=
  ∀ node, HonestNode st.nodes id node →
  st.time ≤ node.time + st.delay ∧
  ∀ w, st.extra.committing w = true ∧ ((node.views w).entry).isSome = true ∧
      (node.views w).start + committingTimer st.delay = st.time →
    AllCommittedAt st.nodes w

def TickOk (st : State Private) : Prop :=
  st.stable = true → ∀ id : NodeID, NodeTickOk st id

def LockCovers (node : Node) (r : ChainAPI.Reads) : Prop :=
  ∀ w qc, (node.views w).locked = some qc →
    ∃ l, r.lockedQC () = some l ∧ w ≤ l.view

def AcceptCovered (node : Node) (r : ChainAPI.Reads) : Prop :=
  ∀ w, ((node.views w).accepted).isSome = true → w ≤ r.curView ()

def RequestsChecked (extra : ExtraState Private) (node : Node)
    (r : ChainAPI.Reads) : Prop :=
  ∀ w b rq, ((node.views w).accepted = some b ∨
      ((extra.send w).bind fun s => blockOf s.1) = some b) →
    b.request = some rq → (r.checkRequest rq ()).isSome = true

def PrepareQCChecks (pcall : PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) : Prop :=
  ∀ qc, r.prepareQC () = some qc → pcall.checkAny priv qc.1 = some qc.2

def InterruptOk (pcall : PrivateCall Private) (priv : Private)
    (r : ChainAPI.Reads) (i : ChainAPI.InterruptR) : Prop :=
  match i with
  | .propose w b qc entry =>
    pcall.checkEntry priv w entry = true ∧ extendsHighQC w b qc = true ∧
    parentOkAt pcall priv b qc = true ∧
    ∃ rq, b.request = some rq ∧ (r.checkRequest rq ()).isSome = true
  | .wake w entry => pcall.checkEntry priv w entry = true
  | .noop => True

def EntersOnStep (pcall : PrivateCall Private) (extra : ExtraState Private)
    (r : ChainAPI.Reads) (node : Node) (id : NodeID) (evt : Event) (w : View) :
    Prop :=
  msgViewOf pcall evt = some w ∨
  ∃ v, w = v + 1 ∧ msgViewOf pcall evt = some v ∧
    (CommitStep pcall extra r (node.views v) id evt v ∨
      ViewChangeStep pcall extra.priv r id evt v)

def ProposeCovered (pcall : PrivateCall Private) (extra : ExtraState Private)
    (node : Node) (id : NodeID) (evt : Event) (r : ChainAPI.Reads)
    (i : ChainAPI.InterruptR) : Prop :=
  match i with
  | .propose w _ _ _ => w ≤ r.curView () ∨ EntersOnStep pcall extra r node id evt w
  | _ => True

def PrepareCovers (node : Node) (r : ChainAPI.Reads) : Prop :=
  ∀ w, (((node.views w).prepared).isSome = true ∨
      ((node.views w).locked).isSome = true ∨
      ((node.views w).commit).isSome = true) →
    ∃ p, r.prepareQC () = some p ∧ w ≤ p.1.view

def EntryReached (node : Node) (r : ChainAPI.Reads) : Prop :=
  ∀ x, ((node.views x).entry).isSome = true → x ≤ r.curView ()

def ContextStep (crypto : Cryptosystem Nonce) (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ∀ node, HonestNode st.nodes dest node →
      LockCovers node ctx.toReads ∧
      AcceptCovered node ctx.toReads ∧
      (∀ id' node', HonestNode st.nodes id' node' →
        RequestsChecked st.extra node' ctx.toReads) ∧
      PrepareQCChecks pcall st.extra.priv ctx.toReads ∧
      InterruptOk pcall st.extra.priv ctx.toReads (ctx.interrupt ()) ∧
      ProposeCovered pcall st.extra node dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.toReads
        (ctx.interrupt ()) ∧
      PrepareCovers node ctx.toReads ∧
      EntryReached node ctx.toReads
  | .global _ => True

inductive Task where
  | decideF (view : View)
  | decideP (view : View) (p : NodeID)
  | advanceF (view : View)
  deriving DecidableEq, Repr, Inhabited

def SomeEntered (nodes : List (Option Node)) (w : View) : Prop :=
  ∃ id node, HonestNode nodes id node ∧ ((node.views w).entry).isSome = true

def HonestSend (ex : ExtraState Private) (u : View) : Prop :=
  ∃ v pf, ex.send u = some (v, some pf)

def NoGap (nodes : List (Option Node)) : Prop :=
  ∀ id node u, HonestNode nodes id node →
    (((node.views u).commit).isSome = true ∨ (node.views u).changed = true) →
    ∃ u', u < u' ∧ ((node.views u').entry).isSome = true

def NoGapFrom (nodes : List (Option Node)) (b : View) : Prop :=
  ∀ id node u, HonestNode nodes id node → b ≤ u →
    (((node.views u).commit).isSome = true ∨ (node.views u).changed = true) →
    ∃ u', u < u' ∧ ((node.views u').entry).isSome = true

theorem NoGapFrom.mono {nodes : List (Option Node)} {b b' : View} (hb : b ≤ b')
    (h : NoGapFrom nodes b) : NoGapFrom nodes b' :=
  fun id node u hn hu hc => h id node u hn (Nat.le_trans hb hu) hc

theorem NoGap.noGapFrom {nodes : List (Option Node)} (h : NoGap nodes) (b : View) :
    NoGapFrom nodes b :=
  fun id node u hn _ hc => h id node u hn hc

def CurReached (st : State Private) (r : ChainAPI.Reads) : Prop :=
  ∃ u, r.curView () ≤ u ∧ SomeEntered st.nodes u

def LockReal (node : Node) (r : ChainAPI.Reads) : Prop :=
  ∀ l, r.lockedQC () = some l →
    ((node.views l.view).locked).isSome = true ∨
    ((node.views l.view).commit).isSome = true

def MayVoteSend (st : State Private) (node : Node) (r : ChainAPI.Reads) :
    Prop :=
  ∀ u v pf p, r.curView () ≤ u → (∀ u', u < u' → ¬ SomeEntered st.nodes u') →
    st.extra.send u = some (v, some pf) →
    HotStuffBlock.decodeProposal pf = some p →
    (node.views u).voted = false →
    ((node.views u).locked).isNone = true →
    ((node.views u).commit).isNone = true →
    HotStuffBlock.mayVote (r.lockedQC ()) p.highQC = true

def NoInterruptAt (ctx : ChainAPI.Context) (w : View) : Prop :=
  (∀ e, ctx.interrupt () ≠ .wake w e) ∧
  ∀ b qc entry, ctx.interrupt () ≠ .propose w b qc entry

def EntryRisesBy (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (id : NodeID) (evt : Event) (ctx : ChainAPI.Context) (u : View) :
    Prop :=
  (∃ e, ctx.interrupt () = .wake u e) ∨
  (ctx.curView () ≤ u ∧ NoInterruptAt ctx (u + 1) ∧
    ((((node.views u).accepted).isNone = true ∧
      ((acceptPay pcall st.extra.priv ctx.toReads id evt u).bind fun p =>
        (HotStuffBlock.decodeProposal p).map (·.entry)).isSome = true) ∨
    EntryVoteStep pcall st.extra.priv id evt u))

def LeaderProposes (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (id : NodeID) (evt : Event) (ctx : ChainAPI.Context) :
    Prop :=
  ∀ u, id = leader st.extra.params st.nodes.length u →
    st.extra.send u = none →
    (node.views u).entry = none →
    (∀ u', u < u' → ¬ SomeEntered st.nodes u') →
    EntryRisesBy pcall st node id evt ctx u →
    ∃ b qc entry, ctx.interrupt () = .propose u b qc entry

def LeaderProposesAt (p : NodeID) (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (id : NodeID) (evt : Event) (ctx : ChainAPI.Context) :
    Prop :=
  id = p → LeaderProposes pcall st node id evt ctx

def WakeCovered (pcall : PrivateCall Private) (extra : ExtraState Private)
    (node : Node) (id : NodeID) (evt : Event) (r : ChainAPI.Reads)
    (i : ChainAPI.InterruptR) : Prop :=
  match i with
  | .wake w _ => r.curView () = w ∨ EntersOnStep pcall extra r node id evt w
  | _ => True

def LiveContextAt (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (id : NodeID) (evt : Event) (ctx : ChainAPI.Context) :
    Prop :=
  ctx.failures () ≤ ctx.curView () ∧
  CurReached st ctx.toReads ∧
  LockReal node ctx.toReads ∧
  MayVoteSend st node ctx.toReads ∧
  LeaderProposes pcall st node id evt ctx ∧
  WakeCovered pcall st.extra node id evt ctx.toReads (ctx.interrupt ())

def LiveContextCore (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (id : NodeID) (evt : Event) (ctx : ChainAPI.Context) :
    Prop :=
  ctx.failures () ≤ ctx.curView () ∧
  CurReached st ctx.toReads ∧
  LockReal node ctx.toReads ∧
  MayVoteSend st node ctx.toReads ∧
  WakeCovered pcall st.extra node id evt ctx.toReads (ctx.interrupt ())

def LiveContextAtP (p : NodeID) (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (id : NodeID) (evt : Event) (ctx : ChainAPI.Context) :
    Prop :=
  LiveContextCore pcall st node id evt ctx ∧
  LeaderProposesAt p pcall st node id evt ctx

def LiveStep (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ∀ node, HonestNode st.nodes dest node →
      LiveContextAt pcall st node dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) ctx
  | .global _ => True

def LiveStepCore (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ∀ node, HonestNode st.nodes dest node →
      LiveContextCore pcall st node dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) ctx
  | .global _ => True

def LiveStepP (p : NodeID) (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ∀ node, HonestNode st.nodes dest node →
      LiveContextAtP p pcall st node dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) ctx
  | .global _ => True

def TimelyFrom (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ∀ node, HonestNode st.nodes dest node →
      DelayOk st.delay (ProtocolDefinitions.duration st.extra.params.duration0
        st.nodes.length (ctx.failures ()))
  | .global _ => True

def TimelyAt (w : View) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ∀ node, HonestNode st.nodes dest node →
      (w ≤ ctx.curView () ∨ ∃ u, w ≤ u ∧ ((node.views u).entry).isSome = true) →
      DelayOk st.delay (ProtocolDefinitions.duration st.extra.params.duration0
        st.nodes.length (ctx.failures ()))
  | .global _ => True

def CommitEntry (p : ViewProof) (u : View) : Prop :=
  ∃ c, HotStuffBlock.decodeEntry p = some (.commit c) ∧ c.view = u

def APremiseAdv (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce) (w : View)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  SomeEntered st.nodes w ∧
  (∀ u, w < u → ¬ SomeEntered st.nodes u) ∧
  NoGapFrom st.nodes w ∧
  st.stable = true ∧
  LiveStepCore pcall crypto st tr

def AConclusionAdv (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce) (w : View)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    ∃ node, HonestNode st.nodes dest node ∧
    ∃ u, w < u ∧ (node.views u).entry = none ∧
      ((nextNodeLocal pcall crypto st node tr).views u).entry.isSome = true
  | .global _ => False

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) :
    Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match task with
  | .decideF w =>
    (∀ id node, HonestNode st.nodes id node → ∀ u, w ≤ u →
      HonestSend st.extra u → ((node.views u).commit).isNone = true) ∧
    (∀ id node, HonestNode st.nodes id node → ∀ u, w ≤ u →
      HonestSend st.extra u → ∀ p, (node.views (u + 1)).entry = some p →
        ¬ CommitEntry p u) ∧
    SomeEntered st.nodes w ∧
    NoGapFrom st.nodes w ∧
    st.stable = true ∧
    LiveStep pcall crypto st tr ∧
    TimelyFrom st tr
    →
    match tr.base with
    | .local_ dest ctx (.message ..) =>
      ∃ node, HonestNode st.nodes dest node ∧
      ∃ u, w ≤ u ∧ HonestSend st.extra u ∧
        (CommitStep pcall st.extra ctx.toReads (node.views u) dest evt u ∨
         ((node.views (u + 1)).entry = none ∧
          ∃ p, ((nextNodeLocal pcall crypto st node tr).views (u + 1)).entry = some p ∧
            CommitEntry p u))
    | _ => False
  | .decideP w q =>
    (∀ id node, HonestNode st.nodes id node → ∀ u, w ≤ u →
      HonestSend st.extra u → ((node.views u).commit).isNone = true) ∧
    (∀ id node, HonestNode st.nodes id node → ∀ u, w ≤ u →
      HonestSend st.extra u → ∀ p, (node.views (u + 1)).entry = some p →
        ¬ CommitEntry p u) ∧
    SomeEntered st.nodes w ∧
    NoGapFrom st.nodes w ∧
    st.stable = true ∧
    (∃ node, HonestNode st.nodes q node) ∧
    LiveStepP q pcall crypto st tr ∧
    TimelyAt w st tr
    →
    match tr.base with
    | .local_ dest ctx (.message ..) =>
      ∃ node, HonestNode st.nodes dest node ∧
      ∃ u, w ≤ u ∧ HonestSend st.extra u ∧
        (CommitStep pcall st.extra ctx.toReads (node.views u) dest evt u ∨
         ((node.views (u + 1)).entry = none ∧
          ∃ p, ((nextNodeLocal pcall crypto st node tr).views (u + 1)).entry = some p ∧
            CommitEntry p u))
    | _ => False
  | .advanceF w =>
    APremiseAdv pcall crypto w st tr → AConclusionAdv pcall crypto w st tr

def MajorityLeft (nodes : List (Option Node)) (w : View) : Prop :=
  Quorum.majority (Partition.count (seqHonest nodes))
    (Partition.count (Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
      nodes[i].isSome && (nodes[i].get!.views w).left))) = true

def EntryJustified (st : State Private) (w : View) (p : ViewProof) : Prop :=
  match HotStuffBlock.decodeEntry p with
  | some .genesis => w = 0
  | some (.commit c) => 1 ≤ w ∧ c.view = w - 1 ∧ st.extra.committed (w-1)
  | some (.viewChange _) => 1 ≤ w ∧ MajorityLeft st.nodes (w-1)
  | none => False

def FreshPayload (nodes : List (Option Node)) (w : View)
    (pc : Option ValueCertificate) : Prop :=
  Quorum.majority (Partition.count (seqHonest nodes))
    (Partition.count (Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
      nodes[i].isSome && (nodes[i].get!.views w).left &&
        decide (match (nodes[i].get!.views w).payload, pc with
          | none, _ => True
          | some _, none => False
          | some x, some c => x.1.view ≤ c.view)))) = true

def CheckAnySecure (pcall : PrivateCall Private) (st : State Private) : Prop :=
  let priv := st.extra.priv
  (∀ c val, pcall.checkAny priv c = some val →
    (blockOf val).isSome = true ∧ st.extra.certified c.view = blockOf val) ∧
  (∀ c val, pcall.checkPrepare priv c = some val →
    pcall.checkAny priv c = some val) ∧
  (∀ c val, pcall.checkPrecommit priv c = some val →
    pcall.checkAny priv c = some val ∧ st.extra.precommitted c.view = true) ∧
  (∀ c val, pcall.checkCommit priv c = some val →
    pcall.checkAny priv c = some val ∧ st.extra.committed c.view = true)

def CheckEntrySecure (pcall : PrivateCall Private) (st : State Private) :
    Prop :=
  let priv := st.extra.priv
  (∀ w p, pcall.checkEntry priv w p = true → EntryJustified st w p) ∧
  pcall.checkEntry priv 0 HotStuffBlock.entryGenesis = true ∧
  (∀ c, (pcall.checkCommit priv c).isSome = true →
    pcall.checkEntry priv (c.view + 1) (HotStuffBlock.entryCommit c) = true) ∧
  (∀ w p c, pcall.checkEntry priv w p = true →
    HotStuffBlock.decodeEntry p = some (.commit c) →
    (pcall.checkCommit priv c).isSome = true)

def NowCommitOk (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (id : NodeID) (evt : Event)
    (now : ChainAPI.Reads → Option (View × QC)) : Prop :=
  ∀ r : ChainAPI.Reads,
    ((now r).isSome = true ↔
      ∃ w, msgViewOf pcall evt = some w ∧
        CommitStep pcall st.extra r (node.views w) id evt w) ∧
    ∀ w c val, now r = some (w, c, val) →
      msgViewOf pcall evt = some w ∧ c.view = w ∧
      pcall.checkCommit st.extra.priv c = some val ∧
      st.extra.committed w = true ∧
      (blockOf val).isSome = true ∧ st.extra.certified w = blockOf val

def NowPhaseOk (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (evt : Event)
    (check : Private → ValueCertificate → Option ViewValue)
    (majority : View → Prop)
    (step : ChainAPI.Reads → ViewNode → View → Prop)
    (now : ChainAPI.Reads → Option (View × QC)) : Prop :=
  ∀ r : ChainAPI.Reads,
    (∀ w, step r (node.views w) w → (now r).isSome = true) ∧
    ∀ w c val, now r = some (w, c, val) →
      msgViewOf pcall evt = some w ∧ c.view = w ∧
      check st.extra.priv c = some val ∧ majority w ∧
      (blockOf val).isSome = true ∧ st.extra.certified w = blockOf val

def NowEnterViewOk (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (id : NodeID) (evt : Event)
    (now : ChainAPI.Reads → Option (View × ViewProof)) : Prop :=
  ∀ r : ChainAPI.Reads,
    (∀ w, AcceptStep pcall st.extra.priv r (node.views w) id evt w →
      ∃ p, now r = some (w, p)) ∧
    ∀ w p, now r = some (w, p) →
      msgViewOf pcall evt = some w ∧ pcall.checkEntry st.extra.priv w p = true ∧
      (((node.views w).accepted.isNone = true ∧
          (acceptPay pcall st.extra.priv r id evt w).bind
            (fun q => (HotStuffBlock.decodeProposal q).map (·.entry)) = some p) ∨
       ((node.views w).entry = none ∧
          voteEntry pcall st.extra.priv id evt w = some p))

def NowEnterViewExact (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (id : NodeID) (evt : Event)
    (now : ChainAPI.Reads → Option (View × ViewProof)) : Prop :=
  ∀ r : ChainAPI.Reads, ∀ w p, (node.views w).entry = none →
    let pentry := (acceptPay pcall st.extra.priv r id evt w).bind
      fun q => (HotStuffBlock.decodeProposal q).map (·.entry)
    ((node.views w).accepted.isNone = true ∧ pentry = some p) ∨
    (¬ ((node.views w).accepted.isNone = true ∧ pentry.isSome = true) ∧
      voteEntry pcall st.extra.priv id evt w = some p) →
    now r = some (w, p)

def NowViewChangeOk (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) (evt : Event)
    (now : ChainAPI.Reads → Option (View × ViewProof × Option QC)) : Prop :=
  ∀ r : ChainAPI.Reads,
    ((now r).isSome = true ↔
      ∃ w, msgViewOf pcall evt = some w ∧
        ViewChangeStep pcall st.extra.priv r id evt w) ∧
    ∀ w p pl, now r = some (w, p, pl) →
      msgViewOf pcall evt = some w ∧
      pcall.checkEntry st.extra.priv (w + 1)
        (HotStuffBlock.entryViewChange p) = true ∧
      pcall.highQCOf st.extra.priv w p = some pl

def NowProposalOk (pcall : PrivateCall Private) (st : State Private)
    (evt : Event)
    (now : ChainAPI.Reads → Option (View × Block × Option QC)) : Prop :=
  ∀ r : ChainAPI.Reads, ∀ w b qc, now r = some (w, b, qc) →
    msgViewOf pcall evt = some w ∧
    ∃ pay prop, (unsealAt pcall st.extra.priv r w pay ()).isSome = true ∧
      HotStuffBlock.decodeProposal pay = some prop ∧ b = prop.block ∧
      (match qc with
       | none => prop.highQC = none
       | some (c, v) => prop.highQC = some c ∧
           pcall.checkAny st.extra.priv c = some v)

def NowProposalAcceptExact (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) (evt : Event)
    (now : ChainAPI.Reads → Option (View × Block × Option QC)) : Prop :=
  ∀ r : ChainAPI.Reads, ∀ w pay prop,
    (match evt with
     | .message msg sigs => ∀ q,
         pcall.vproof w (unsealAt pcall st.extra.priv r w) st.extra.priv id
           msg sigs = some q →
         (unsealAt pcall st.extra.priv r w q ()).isSome = false
     | _ => False) →
    acceptPay pcall st.extra.priv r id evt w = some pay →
    HotStuffBlock.decodeProposal pay = some prop →
    (prop.highQC = none → now r = some (w, prop.block, none)) ∧
    (∀ c v, prop.highQC = some c → c.view ≠ w →
      pcall.checkAny st.extra.priv c = some v →
      now r = some (w, prop.block, some (c, v)))

def NowProposalVoteExact (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) (evt : Event)
    (now : ChainAPI.Reads → Option (View × Block × Option QC)) : Prop :=
  ∀ r : ChainAPI.Reads, ∀ w pay prop,
    votePay pcall st.extra.priv r id evt w = some pay →
    HotStuffBlock.decodeProposal pay = some prop →
    (prop.highQC = none → now r = some (w, prop.block, none)) ∧
    (∀ c v, prop.highQC = some c → c.view ≠ w →
      pcall.checkAny st.extra.priv c = some v →
      now r = some (w, prop.block, some (c, v)))

def NowProposalExact (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) (evt : Event)
    (now : ChainAPI.Reads → Option (View × Block × Option QC)) : Prop :=
  NowProposalAcceptExact pcall st id evt now ∧
  NowProposalVoteExact pcall st id evt now

def HighQCOfOk (pcall : PrivateCall Private) (st : State Private)
    (q : View → ViewProof →
      RuntimeLibrary.FutureOption (Option (ValueCertificate × ViewValue))) :
    Prop :=
  (∀ w p, q w p () = pcall.highQCOf st.extra.priv w p ∧
    ((q w p ()).isSome = true →
      pcall.checkEntry st.extra.priv (w + 1)
        (HotStuffBlock.entryViewChange p) = true ∧
      FreshPayload st.nodes w ((q w p ()).get!.map (·.1)) ∧
      ∀ c val, q w p () = some (some (c, val)) →
        pcall.checkAny st.extra.priv c = some val)) ∧
  (∀ w p vc, pcall.checkEntry st.extra.priv w p = true →
    HotStuffBlock.decodeEntry p = some (.viewChange vc) →
    (q (w - 1) vc ()).isSome = true)

def NowPrecommitStores (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (id : NodeID) (evt : Event)
    (now : ChainAPI.Reads → Option (View × QC)) : Prop :=
  ∀ r w c val, now r = some (w, c, val) →
    ((node.views w).locked).isSome = true ∨
    ((node.views w).commit).isSome = true ∨
    CommitStep pcall st.extra r (node.views w) id evt w ∨
    (PrecommitStep pcall st.extra r (node.views w) id evt w ∧
      ((node.views w).accepted.isSome = true ∨
        AdoptStep pcall st.extra.priv r (node.views w) id evt w))

def LeaderQuietC (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) : Prop :=
  ∀ w u msg sigs, id = leader st.extra.params st.nodes.length w →
    st.extra.send w = none → pcall.proposal w u st.extra.priv id msg sigs = none

def PproofAuthoredC (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) : Prop :=
  ∀ w u msg sigs p,
    (∃ n, HonestNode st.nodes (leader st.extra.params st.nodes.length w) n) →
    pcall.pproof w u st.extra.priv id msg sigs = some p →
    ∃ v, st.extra.send w = some (v, some p)

def QueryValid (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) (evt : Event) (query : ChainAPI.Query) : Prop :=
  (∀ node, HonestNode st.nodes id node →
    NowCommitOk pcall st node id evt query.nowCommit ∧
    NowPhaseOk pcall st node evt pcall.checkPrepare
      (fun w => (st.extra.certified w).isSome = true)
      (fun r vn w => PrepareStep pcall st.extra.priv r vn id evt w)
      query.nowPrepare ∧
    NowPhaseOk pcall st node evt pcall.checkPrecommit
      (fun w => st.extra.precommitted w = true)
      (fun r vn w => PrecommitStep pcall st.extra r vn id evt w)
      query.nowPrecommit ∧
    NowEnterViewOk pcall st node id evt query.nowEnterView ∧
    NowViewChangeOk pcall st id evt query.nowViewChangeCertificate ∧
    NowProposalOk pcall st evt query.nowProposal ∧
    NowEnterViewExact pcall st node id evt query.nowEnterView ∧
    NowProposalExact pcall st id evt query.nowProposal ∧
    NowPrecommitStores pcall st node id evt query.nowPrecommit ∧
    LeaderQuietC pcall st id ∧ PproofAuthoredC pcall st id) ∧
  (∀ cert, query.checkCertificate cert () =
    pcall.checkAny st.extra.priv cert) ∧
  (∀ w p, query.checkEntry w p () = pcall.checkEntry st.extra.priv w p) ∧
  HighQCOfOk pcall st query.highQCOf ∧
  CheckAnySecure pcall st ∧
  CheckEntrySecure pcall st

def ReadsEquivalence (r r' : ChainAPI.Reads) : Prop :=
  r.curView () = r'.curView () ∧
  (∀ w, r.entryProof w = r'.entryProof w) ∧
  r.lockedQC () = r'.lockedQC () ∧
  r.prepareQC () = r'.prepareQC () ∧
  (∀ rq, r.checkRequest rq () = r'.checkRequest rq ()) ∧
  r.heldRequest () = r'.heldRequest () ∧
  r.failures () = r'.failures ()

def ContextEquivalence (ctx ctx' : ChainAPI.Context) : Prop :=
  ctx.interrupt () = ctx'.interrupt () ∧ ReadsEquivalence ctx.toReads
    ctx'.toReads

def QueryEquivalence (qy qy' : ChainAPI.Query) : Prop :=
  (∀ r r', ReadsEquivalence r r' →
    qy.nowPrepare r = qy'.nowPrepare r' ∧
    qy.nowPrecommit r = qy'.nowPrecommit r' ∧
    qy.nowCommit r = qy'.nowCommit r' ∧
    qy.nowViewChangeCertificate r = qy'.nowViewChangeCertificate r' ∧
    qy.nowEnterView r = qy'.nowEnterView r' ∧
    qy.nowProposal r = qy'.nowProposal r') ∧
  (∀ w p, qy.checkEntry w p () = qy'.checkEntry w p ()) ∧
  (∀ w p, qy.highQCOf w p () = qy'.highQCOf w p ()) ∧
  (∀ cert, qy.checkCertificate cert () = qy'.checkCertificate cert ())

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig ChainAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := ChainAPI.Context
  Query := ChainAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

noncomputable def spec [MsgKey Message] :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvctx := ContextEquivalence,
      Eqvqy := QueryEquivalence,
      Init := fun pcall0 _ => Init pcall0,
      Tickp := TickOk,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec),
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto }

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun crypto codec pcall0 => ContextStep crypto (pcall0 codec)

abbrev Route (Private Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route Params CNode (ExtraState Private)
    (ExtraTransition Private) Node Message ChainAPI.Context Nonce Task Prefix

def Reachable [MsgKey Message] (pcall : Codec.Bytes Message → PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option ChainAPI.Parameters))
    (rte : Route Private ChainAPI.Parameters CNode Message Nonce Prefix)
    (prog : NetworkAbstraction.Program ChainAPI.Parameters CNode Message
        ChainAPI.Context)
    (iface : ProofBuilder.Interface CNode Message ChainAPI.Query) : Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec pcall
    contextStep

noncomputable def proofSpec [MsgKey Message] : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractChain
