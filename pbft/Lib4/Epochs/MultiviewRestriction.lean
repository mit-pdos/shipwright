import Lib4.Epochs.Guards
import Lib4.EpochVote.Guards
import Lib4.Epochs.Spec
import Lib4.EpochVote.Spec
import Framework.Link.Spec
import Lib4.Pbft3.EpochMultiviewImplementation
import Lib4.Pbft3.ParamsQuorum
import Framework.Std.Lemmas
import Framework.Link.ParamsProof
import Framework.Link.AbstractProof
import Framework.Linkaux.OkFrom

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EpochMultiviewRestriction

abbrev ExtraState (P : Type) := Nat → Option (AbstractEpochVote.ExtraState P)

abbrev Node := Nat → Option AbstractEpochVote.Node

abbrev State (P : Type) := ProofBuilder.AbstractState (ExtraState P) Node

abbrev ExtraTransition (P : Type) := Nat → AbstractEpochVote.ExtraTransition P

abbrev Context := JoinProgram.MapContext Nat EpochVoteAPI.Context

abbrev Transition (P Nonce : Type) :=
  AbstractNetwork.Transition EpochMultiviewAPI.Context Nonce (ExtraTransition P)

abbrev Query := ProgramBuilder.NatQuery EpochVoteAPI.Query

abbrev Task := Nat × AbstractEpochVote.Task

abbrev Message (M : Type) := Nat × M

abbrev sig (PC P M : Type) :
    ProofBuilder.Sig EpochMultiviewAPI.Parameters PC M :=
  .mk (ExtraState P) (ExtraTransition P) Node Context Query Task

abbrev Vertex (PC P M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P M) Nonce

abbrev PrePrivateCall (M P : Type) :=
    Codec.Bytes M → AbstractEpochVote.PrivateCall P

structure Private (P : Type) where
  extra : ExtraState P
  nodes : List (Option Node)

abbrev Edge (P M Nonce : Type) :=
  ProofBuilder.AbstractEdge (ExtraState P)
    (AbstractEpochs.ExtraState (Private P))
    (ExtraTransition P)
    (AbstractEpochs.ExtraTransition (Private P))
    Node
    AbstractEpochs.Node
    M
    Query
    EpochMultiviewAPI.Context
    Nonce
    Task
    AbstractEpochs.Task
    (Nat × Nat)

def interpretPrivate {P : Type} (st : State P) : Private P :=
  { extra := st.extra, nodes := st.nodes }

def LeafCheck {M P : Type}
    (pcall0 : PrePrivateCall M P) (codeck : Codec.Bytes M) (priv : P)
    (cp : EpochVoteAPI.CheckPayloadQ) (pf : ViewProof) : Prop :=
  (pcall0 codeck).Check priv cp pf

def leafCertificate {M P : Type}
    (pcall0 : PrePrivateCall M P) (codeck : Codec.Bytes M) (priv : P)
    (cp : EpochVoteAPI.CheckPayloadQ) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewProof :=
  (pcall0 codeck).certificate priv cp id msg sigs

def LeafAmplifies {P : Type} (pcall : AbstractEpochVote.PrivateCall P)
    (x : AbstractEpochVote.ExtraState P) (size : Nat)
    (node : AbstractEpochVote.Node) (cp : EpochVoteAPI.CheckPayloadQ)
    (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  node.voted.isNone = true ∧
  (let v := pcall.vote x.priv msg sigs
   v.isSome = true ∧
   v.get!.1 ∉ node.votes ∧
   cp v.get!.2 () = true ∧
   Quorum.superminority size (node.votes.size + 1) = true)

def LeafCertConds {P : Type} (pcall : AbstractEpochVote.PrivateCall P)
    (x : AbstractEpochVote.ExtraState P) (size : Nat)
    (node : AbstractEpochVote.Node) (cp : EpochVoteAPI.CheckPayloadQ)
    (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  ¬ node.cert size = true ∧
  (let v := pcall.vote x.priv msg sigs
   v.isSome = true ∧
   v.get!.1 ∉ node.votes ∧
   cp v.get!.2 () = true ∧
   Quorum.supermajority size (node.votes.size + 1) = true)

def LeafCounts {P : Type} (pcall : AbstractEpochVote.PrivateCall P)
    (x : AbstractEpochVote.ExtraState P)
    (node : AbstractEpochVote.Node) (cp : EpochVoteAPI.CheckPayloadQ)
    (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  let v := pcall.vote x.priv msg sigs
  v.isSome = true ∧
  v.get!.1 ∉ node.votes ∧
  cp v.get!.2 () = true

def privateRecords {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P) (epoch : Nat)
    (cert : ViewProof) : Option AbstractEpochs.Records :=
  if epoch = 0 then
    none
  else
    let e1 : Nat := epoch - 1
    if h : Dafny.IMap.Mem priv.extra e1 then
      (pcall0 (JoinProgram.codecAt codec e1)).records
          (Dafny.IMap.get priv.extra e1 h).priv cert
    else
      none

def CheckAt {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M))
    (priv : Private P) (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ)
    (epoch : Nat) (cert : ViewProof) : Prop :=
  if epoch = 0 then
    cert = ByteArray.empty
  else
    let e1 : Nat := epoch - 1
    ∃ h : Dafny.IMap.Mem priv.extra e1,
      LeafCheck pcall0 (JoinProgram.codecAt codec e1)
        (Dafny.IMap.get priv.extra e1 h).priv
        (EpochMultiviewImplementation.at_ checkPayload e1) cert

def PrivateCheck {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) (epoch : Nat)
    (cert : ViewProof) : Prop :=
  CheckAt pcall0 codec priv checkPayload epoch cert

def certificateOf {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M))
    (priv : Private P) (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    Option (Nat × ViewProof) :=
  let ores := codec.dec msg
  match ores with
  | none => none
  | some r =>
    if h : Dafny.IMap.Mem priv.extra r.1 then
      let e := r.1
      let c := leafCertificate pcall0 (JoinProgram.codecAt codec e)
        (Dafny.IMap.get priv.extra e h).priv
          (EpochMultiviewImplementation.at_ checkPayload e) id
        msg sigs
      if c.isSome = true then some (e + 1, c.get!) else none
    else
      none

def privateCertificate {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) :
    Option (Nat × ViewProof) :=
  certificateOf pcall0 codec priv checkPayload id msg sigs

noncomputable def amplifiesOf {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M))
    (priv : Private P) (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ)
    (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option Nat :=
  let ores := codec.dec msg
  match ores with
  | none => none
  | some r =>
    let e := r.1
    if ∃ h : Dafny.IMap.Mem priv.extra e,
        id < priv.nodes.length ∧ priv.nodes[id]!.isSome = true ∧
        Dafny.IMap.Mem priv.nodes[id]!.get! e ∧
        LeafAmplifies (pcall0 (JoinProgram.codecAt codec e))
          (Dafny.IMap.get priv.extra e h)
          priv.nodes.length (priv.nodes[id]!.get! e).get!
          (EpochMultiviewImplementation.at_ checkPayload e) msg sigs
    then
      some e
    else
      none

noncomputable def privateAmplifies {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option Nat :=
  amplifiesOf pcall0 codec priv checkPayload id msg sigs

def countsOf {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M))
    (priv : Private P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option (Nat × Runtime.Message) :=
  let ores := codec.dec msg
  match ores with
  | none => none
  | some r =>
    let e := r.1
    if h : Dafny.IMap.Mem priv.extra e ∧ id < priv.nodes.length ∧
        priv.nodes[id]!.isSome = true ∧
        Dafny.IMap.Mem priv.nodes[id]!.get! e then
      let v := (pcall0 (JoinProgram.codecAt codec e)).vote
        (Dafny.IMap.get priv.extra e h.1).priv msg sigs
      if v.isSome = true ∧ v.get!.1 ∉ (priv.nodes[id]!.get! e).get!.votes then
        some (e, v.get!.2)
      else
        none
    else
      none

def privateCounts {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) :
    Option (Nat × Runtime.Message) :=
  countsOf pcall0 codec priv id msg sigs

def privateInstance {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) : Option Nat :=
  let ores := codec.dec msg
  match ores with
  | some r => some r.1
  | none => none

noncomputable def interpretPrivateCall {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M)) :
    AbstractEpochs.PrivateCall (Private P) :=
  { records := privateRecords pcall0 codec,
    Check := PrivateCheck pcall0 codec,
    certificate := privateCertificate pcall0 codec,
    amplifies := privateAmplifies pcall0 codec,
    instance_ := privateInstance codec,
    counts := privateCounts pcall0 codec }

def interpretParams {P : Type} (st : State P) : AbstractEpochs.Parameters :=
  if h : Dafny.IMap.Mem st.extra 0 then
    { duration0 := (Dafny.IMap.get st.extra 0 h).params.duration0 }
  else
    { duration0 := 0 }

def HasCert (nodes : List (Option Node)) (e : Nat) : Prop :=
  ∃ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true ∧
    Dafny.IMap.Mem nodes[id]!.get! e ∧
      (nodes[id]!.get! e).get!.cert nodes.length = true

def certsOf {P : Type} (st : State P) : Set Nat :=
  ({0} : Set Nat) ∪ ((fun e : Nat => e + 1) ''
        {e : Nat | Dafny.IMap.Mem st.extra e ∧ HasCert st.nodes e})

noncomputable def castOf {P : Type} (st : State P) (e : Nat) :
    Dafny.Map NodeID Runtime.Message :=
  AbstractEpochVote.castOf (ProofBuilder.nodesOverNat st.nodes e)

noncomputable def interpretExtraAt {P : Type} (st : State P) :
    AbstractEpochs.ExtraState (Private P) :=
  { params := interpretParams st,
    priv := interpretPrivate st,
    certs := certsOf st,
    cast := castOf st }

noncomputable def interpretExtra {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) : AbstractEpochs.ExtraState (Private P) :=
  interpretExtraAt st

def votedOf (node : Node) : Set Nat :=
  {e : Nat | Dafny.IMap.Mem node e ∧ (node e).get!.voted.isSome = true}

def countedOf (node : Node) : Set (Nat × Runtime.Message) :=
  {ep : Nat × Runtime.Message | ∃ (e : Nat) (pay : Runtime.Message),
    (Dafny.IMap.Mem node e ∧ pay ∈ (node e).get!.votes.values) ∧ ep = (e, pay)}

def interpretNodeAt (node : Node) : AbstractEpochs.Node :=
  { voted := votedOf node, counted := countedOf node }

def interpretNode {M P : Type} (codec : Codec.Bytes (Message M)) (st : State P)
    (id : NodeID) (node : Node) : AbstractEpochs.Node :=
  interpretNodeAt node

noncomputable def simVertex {M P Nonce : Type} :
    Vertex (PrePrivateCall M P) P (Message M) Nonce :=
  ProofBuilder.treeOverNatVertex EpochMultiviewImplementation.pp
    (AbstractEpochVote.spec (Private := P) (Message := M) (Nonce := Nonce))

noncomputable def simRtr {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
  let vx := simVertex (M := M) (P := P) (Nonce := Nonce)
  let brtr :=
    ProofBuilder.restrictTransition EpochMultiviewImplementation.context crypto
    codec vx.ctx0 qy tr.base
  { base := brtr, abs := tr.abs }

noncomputable def simNext {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) : State P :=
  let vx := simVertex (M := M) (P := P) (Nonce := Nonce)
  let rtr := simRtr pcall0 cparams crypto codec st tr qy
  ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
    (vx.node' crypto codec pcall0) st rtr

def instSt {P : Type} (st : State P) (key : Nat)
    (h : Dafny.IMap.Mem st.extra key) : AbstractEpochVote.State P :=
  ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra key h,
    ProofBuilder.nodesOverNat st.nodes key⟩

noncomputable def instTr {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : Nat) :
    AbstractEpochVote.Transition P Nonce :=
  let ctx0 := ProofBuilder.treeOverNatContext0
    (AbstractEpochVote.spec (Private := P) (Message := M) (Nonce := Nonce))
  let rtr := simRtr pcall0 cparams crypto codec st tr qy
  let rtr0 := ProofBuilder.wrapTransition crypto codec ctx0 st rtr.base
  JoinNetwork.transitionAt codec { base := rtr0, abs := rtr.abs } key

noncomputable def interpretTransition {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    AbstractEpochs.ExtraTransition (Private P) :=
  let st' := simNext pcall0 cparams crypto codec st tr qy
  { priv := interpretPrivate st' }

def measure_ {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractEpochs.Task)
    (st : State P) : (Nat × Nat) × ProofBuilder.AbstractTask Task :=
  if ¬ st.stable = true then
    ((1, 0), ProofBuilder.AbstractTask.stabilizeF)
  else
    ((0, 0), ProofBuilder.AbstractTask.extraF
        (atask.epoch, AbstractEpochVote.Task.certifyF))

def KeysInState {P : Type} (extra : ExtraState P) : Prop :=
  ∀ e : Nat, Dafny.IMap.Mem extra e

def KeysInNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (e : Nat), id < nodes.length ∧
    nodes[id]!.isSome = true → Dafny.IMap.Mem nodes[id]!.get! e

def honestPart (nodes : List (Option Node)) : Partition.T :=
  nodes.map Option.isSome

def HonestQuorum (nodes : List (Option Node)) : Prop :=
  Quorum.supermajority nodes.length (Partition.count (honestPart nodes)) = true

def InvarAt {P : Type} (st : State P) : Prop :=
  KeysInState st.extra ∧
  KeysInNodes st.nodes ∧
  HonestQuorum st.nodes

def Invar {P Message Nonce : Type} (pcall0 : PrePrivateCall Message P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Nat × Message))
    (st : State P) : Prop :=
  InvarAt st

noncomputable def refinement {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) : Edge P (Message M) Nonce :=
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition pcall0 cparams,
    measure := measure_,
    Invar := Invar pcall0 }

def Traverses {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Nat × M))
    (aparams : List (Option EpochMultiviewAPI.Parameters)) : Prop :=
  let spec := AbstractEpochVote.spec (Private := P) (Message := M)
    (Nonce := Nonce)
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall0 aparams crypto)
    EpochMultiviewImplementation.context
    EpochMultiviewImplementation.interface
    cparams
    aparams
    (ProofBuilder.treeOverNatVertex EpochMultiviewImplementation.pp spec) pcall0
    AbstractEpochs.spec (interpretPrivateCall pcall0)
    (ProofBuilder.treeOverNatContextStep spec AbstractEpochVote.contextStep)
    AbstractEpochs.contextStep

noncomputable def proof {M P Nonce : Type} :
    ProofBuilder.Edge Nonce (Nat × Nat) (sig (PrePrivateCall M P) P (Message M))
    (AbstractEpochs.sig
        (Codec.Bytes (Nat × M) → AbstractEpochs.PrivateCall (Private P))
        (Private P) (Message M)) :=
  let spec := AbstractEpochVote.spec (Private := P) (Message := M)
    (Nonce := Nonce)
  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.Agree
              (fun p : EpochVoteAPI.Parameters => p.toPublicParameters))
          EpochMultiviewImplementation.pp,
        vx :=
          ProofBuilder.treeOverNatVertex EpochMultiviewImplementation.pp spec },
    aspec := AbstractEpochs.proofSpec,
    apcall := interpretPrivateCall (M := M) (P := P),
    prog := EpochMultiviewImplementation.edge,
    ImplParamsOk := fun _ => ProofBuilder.Params.HonestQuorum,
    cContextStep :=
      ProofBuilder.treeOverNatContextStep spec AbstractEpochVote.contextStep,
    aContextStep := AbstractEpochs.contextStep }

attribute [-simp] List.getElem!_eq_getElem?_getD

theorem computeParams_get {MPP PP : Type} (params : List (Option MPP))
    (pgen : Nat → MPP → PP) (k i : Nat) (h : i < params.length) :
    (JoinNetwork.computeParams params pgen k)[i]! =
      (match params[i] with | some p => some (pgen k p) | none => none) := by
  rw [List.getElem!_eq_getElem _ _
      (by simpa [JoinNetwork.computeParams] using h)]
  simp only [JoinNetwork.computeParams, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  rfl

theorem param_refinement {M P Nonce : Type}
    (aparams : List (Option EpochMultiviewAPI.Parameters))
    (h : (proof (M := M) (P := P) (Nonce := Nonce)).aspec.ParamsOk aparams) :
    (proof (M := M) (P := P) (Nonce := Nonce)).cspec.ParamsOk
      (ProofBuilder.mapParams (proof (M := M) (P := P) (Nonce := Nonce)).prog.pp
        aparams) := by
  show ProofBuilder.TreeOverNatParamsOk
    (ProofBuilder.Params.Agree
        (fun p : EpochVoteAPI.Parameters => p.toPublicParameters))
    EpochMultiviewImplementation.pp
      (ProofBuilder.mapParams Function_.identity aparams)
  obtain ⟨pub, hpub⟩ := h
  rw [ProofBuilder.Params.mapParams_identity]
  intro k
  refine ⟨{ duration0 := pub.duration0, view := k }, fun i p hp => ?_⟩
  rw [ProofBuilder.Params.computeParams_map, honestNode_map] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  exact EpochVoteAPI.PublicParameters.ext
    (congrArg EpochMultiviewAPI.PublicParameters.duration0 (hpub i a ha)) rfl

theorem queryEquivalence_symmetric (qy qy' : EpochMultiviewAPI.Query)
    (h : AbstractEpochs.QueryEquivalence qy qy') :
    AbstractEpochs.QueryEquivalence qy' qy := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have sy : ∀ cp cp', AbstractEpochs.CheckPayloadEquivalent cp cp' →
      AbstractEpochs.CheckPayloadEquivalent cp' cp := fun _ _ hc e pay =>
        (hc e pay).symm
  exact ⟨fun cp cp' hc => (h1 cp' cp (sy _ _ hc)).symm,
    fun cp cp' e pf hc => (h2 cp' cp e pf (sy _ _ hc)).symm, fun e pf =>
      (h3 e pf).symm,
    fun cp cp' hc => (h4 cp' cp (sy _ _ hc)).symm, fun e => (h5 e).symm,
      fun b => (h6 b).symm⟩

theorem queryEquivalence_transitive (qy qy' qy'' : EpochMultiviewAPI.Query)
    (h1 : AbstractEpochs.QueryEquivalence qy qy')
    (h2 : AbstractEpochs.QueryEquivalence qy' qy'') :
    AbstractEpochs.QueryEquivalence qy qy'' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  have rf : ∀ cp, AbstractEpochs.CheckPayloadEquivalent cp cp :=
      fun _ _ _ => rfl
  exact ⟨fun cp cp'' hc => (a1 cp cp'' hc).trans (b1 cp'' cp'' (rf _)),
    fun cp cp'' e pf hc => (a2 _ _ e pf hc).trans (b2 _ _ e pf (rf _)),
    fun e pf => (a3 e pf).trans (b3 e pf), fun cp cp'' hc =>
      (a4 _ _ hc).trans (b4 _ _ (rf _)),
    fun e => (a5 e).trans (b5 e), fun b => (a6 b).trans (b6 b)⟩

theorem side_query_relation :
    Equivalence_.Relation AbstractEpochs.QueryEquivalence :=
  ⟨fun x y => ⟨queryEquivalence_symmetric x y, queryEquivalence_symmetric y x⟩,
    fun x y z ⟨a, b⟩ => queryEquivalence_transitive x y z a b⟩

theorem queryValid_equivalent {Pr Msg : Type} (pc : AbstractEpochs.PrivateCall Pr)
    (codec : Codec.Bytes Msg)
    (st : AbstractEpochs.State Pr) (id : NodeID)
    (evt : Event) (qy qy' : EpochMultiviewAPI.Query)
    (h1 : AbstractEpochs.QueryEquivalence qy qy')
    (h2 : AbstractEpochs.QueryValid pc codec st id evt qy) :
    AbstractEpochs.QueryValid pc codec st id evt qy' := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h1
  have rf : ∀ cp, AbstractEpochs.CheckPayloadEquivalent cp cp :=
      fun _ _ _ => rfl
  unfold AbstractEpochs.QueryValid at h2 ⊢
  simp only [ifHonest_eq_ite_get!] at h2 ⊢
  by_cases hc : id < st.nodes.length ∧ st.nodes[id]!.isSome = true
  · simp only [hc, and_self, ↓reduceIte] at h2 ⊢
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := h2
    refine ⟨fun e => by rw [← e5 e]; exact q1 e, fun b => by rw
                                                              [← e6 b]; exact q2
                                                              b,
      fun cp e pf => by rw [← e2 cp cp e pf (rf cp)]; exact q3 cp e pf,
      fun e pf => by rw [← e3 e pf]; exact q4 e pf, q5, q6, q7,
      fun cp => by rw [← e4 cp cp (rf cp)]; exact q8 cp,
      q9.1, fun cp => by rw [← e1 cp cp (rf cp)]; exact q9.2 cp⟩
  · simp only [hc, ↓reduceIte]

theorem side_queryValidCompatible {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) :
    ProofBuilder.QueryValidCompatible AbstractEpochs.QueryEquivalence
      (AbstractEpochs.QueryValid
          (interpretPrivateCall pcall0 codec) codec) := by
  intro st id evt qy qy' heq
  exact ⟨queryValid_equivalent _ codec st id evt qy qy' heq,
    queryValid_equivalent _ codec st id evt qy' qy
      (queryEquivalence_symmetric _ _ heq)⟩

theorem inst_queries_equivalent {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (qy qy' : Query) (h : ProofBuilder.TreeOverNatQueryEquiv
      (AbstractEpochVote.spec (Private := P) (Message := M) (Nonce := Nonce))
      qy qy') :
    ∀ key : Nat, AbstractEpochVote.QueryEquivalence (qy.fn key)
      (qy'.fn key) := by
  intro key
  exact h key

theorem context_keys_equivalent {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (evt : Event) (qy qy' : Query)
    (ctx ctx' : EpochMultiviewAPI.Context) (h : ctx = ctx') :
    let spec := AbstractEpochVote.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let eqvctx := ProofBuilder.TreeOverNatContextEquiv spec
    eqvctx (EpochMultiviewImplementation.context codec evt qy ctx)
      (EpochMultiviewImplementation.context codec evt qy' ctx') := by
  intro spec eqvctx
  subst h
  have e : ∀ (q : Query) (c : EpochMultiviewAPI.Context),
      (EpochMultiviewImplementation.context codec evt q c).kctx =
        EpochMultiviewImplementation.contextMap q c := by
    intro q c; unfold EpochMultiviewImplementation.context
    cases evt <;> try rfl
    simp only; split <;> rfl
  refine ⟨?_, ?_⟩
  · unfold EpochMultiviewImplementation.context
    cases evt <;> try rfl
  · intro key
    show _ = _
    rw [e, e]
    rfl

theorem side_queryContextCompatible {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EpochMultiviewAPI.Parameters)) :
    let spec := AbstractEpochVote.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    ProofBuilder.QueryContextCompatible
      codec EpochMultiviewImplementation.context
      (ProofBuilder.TreeOverNatQueryEquiv spec)
      (ProofBuilder.TreeOverNatContextEquiv spec) := by
  intro spec evt ctx qy qy' _
  exact context_keys_equivalent (P := P) (Nonce := Nonce) pcall0
      (ProofBuilder.mapParams Function_.identity aparams) crypto
      codec evt qy qy' ctx ctx rfl

theorem maxVoted_equivalent (qy qy' : Query) (bound : Nat)
    (h : ∀ e : Nat, (qy.fn e).voted () = (qy'.fn e).voted ()) :
    EpochMultiviewImplementation.maxVotedHelper qy bound =
      EpochMultiviewImplementation.maxVotedHelper qy' bound := by
  induction bound with
  | zero =>
    unfold EpochMultiviewImplementation.maxVotedHelper
    simp [h 0]
  | succ n ih =>
    rw [EpochMultiviewImplementation.maxVotedHelper.eq_def qy (n + 1),
      EpochMultiviewImplementation.maxVotedHelper.eq_def qy' (n + 1)]
    simp [h (n + 1), ih]

theorem side_queryEquivalencePreserved {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EpochMultiviewAPI.Parameters)) :
    let spec := AbstractEpochVote.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    ProofBuilder.QueryEquivalencePreserved codec
      (ProofBuilder.TreeOverNatQueryEquiv spec)
      AbstractEpochs.QueryEquivalence
      EpochMultiviewImplementation.interface := by
  intro spec evt qy qy' heq
  have hk := inst_queries_equivalent (M := M) (P := P) (Nonce := Nonce) pcall0
        (ProofBuilder.mapParams Function_.identity aparams)
      crypto codec qy qy' heq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cp cp' hc
    show EpochMultiviewImplementation.nowCertificateHelper codec evt qy cp =
      EpochMultiviewImplementation.nowCertificateHelper codec evt qy' cp'
    unfold EpochMultiviewImplementation.nowCertificateHelper
    cases evt with
    | message emsg _ =>
      simp only
      cases codec.dec emsg with
      | none => rfl
      | some m =>
        simp only
        rw [(hk m.1).2.2.1 (EpochMultiviewImplementation.at_ cp m.1)
          (EpochMultiviewImplementation.at_ cp' m.1) (fun pay => hc m.1 pay)]
    | _ => rfl
  · intro cp cp' e pf hc
    show EpochMultiviewImplementation.checkEpochHelper qy cp e pf () =
      EpochMultiviewImplementation.checkEpochHelper qy' cp' e pf ()
    unfold EpochMultiviewImplementation.checkEpochHelper
    split
    · rfl
    · exact (hk (e-1)).2.2.2.1 _ _ pf (fun pay => hc (e-1) pay)
  · intro e pf
    show EpochMultiviewImplementation.mergeHelper qy e pf =
      EpochMultiviewImplementation.mergeHelper qy' e pf
    unfold EpochMultiviewImplementation.mergeHelper
    rw [(hk (e-1)).2.2.2.2.1 pf]
  · intro cp cp' hc
    show EpochMultiviewImplementation.nowVoteHelper codec evt qy cp =
      EpochMultiviewImplementation.nowVoteHelper codec evt qy' cp'
    unfold EpochMultiviewImplementation.nowVoteHelper
    cases evt with
    | message emsg _ =>
      simp only
      cases codec.dec emsg with
      | none => rfl
      | some m =>
        simp only
        rw [(hk m.1).2.2.2.2.2 (EpochMultiviewImplementation.at_ cp m.1)
          (EpochMultiviewImplementation.at_ cp' m.1) (fun pay => hc m.1 pay)]
    | _ => rfl
  · intro e
    exact (hk e).1
  · intro b
    exact maxVoted_equivalent qy qy' b (fun e => (hk e).1)

theorem side_contextEquivalencePreserved {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EpochMultiviewAPI.Parameters)) :
    let spec := AbstractEpochVote.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    ProofBuilder.ContextEquivalencePreserved codec
      EpochMultiviewImplementation.context
      (ProofBuilder.TreeOverNatQueryEquiv spec)
      (ProofBuilder.TreeOverNatContextEquiv spec)
      Eq := by
  intro spec evt qy ctx ctx' h
  exact context_keys_equivalent (P := P) (Nonce := Nonce) pcall0
    (ProofBuilder.mapParams Function_.identity aparams) crypto
    codec evt qy qy ctx ctx' h.2

theorem computeParams_at (aparams : List (Option EpochMultiviewAPI.Parameters))
    (key : Nat) :
    let cp := JoinNetwork.computeParams
      (ProofBuilder.mapParams Function_.identity aparams)
      EpochMultiviewImplementation.pp key
    cp.length = aparams.length ∧
    ∀ i : Nat, i < aparams.length →
      cp[i]! = (if aparams[i]!.isSome = true then
        some (EpochMultiviewImplementation.pp key aparams[i]!.get!) else
          none) := by
  simp only [ProofBuilder.Params.mapParams_identity]
  refine ⟨JoinNetwork.computeParams_spec _ _ _, fun i hi => ?_⟩
  rw [computeParams_get _ _ _ _ hi, List.getElem!_eq_getElem _ _ hi]
  cases aparams[i] <;> rfl

theorem initAt_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (key : Nat)
    (h : ProofBuilder.TreeOverNatInit EpochMultiviewImplementation.pp
        (AbstractEpochVote.spec (Private := P) (Message := M) (Nonce := Nonce))
        pcall0 (ProofBuilder.mapParams Function_.identity aparams) st) :
    ∃ hk : Dafny.IMap.Mem st.extra key, ProofBuilder.KeyInNodes st.nodes key ∧
      ProofBuilder.PublicInit (S := AbstractEpochVote.sig
          (Codec.Bytes M → AbstractEpochVote.PrivateCall P) P M)
        (JoinNetwork.computeParams
          (ProofBuilder.mapParams Function_.identity aparams)
          EpochMultiviewImplementation.pp key)
        (AbstractEpochVote.Init (Private := P))
        (instSt st key hk) := by
  obtain ⟨hk, hn, hi⟩ := h key
  exact ⟨hk, hn, hi⟩

theorem nodesOverNat_get {N : Type} [Inhabited N]
    (nodes : List (Option (Nat → Option N)))
    (k i : Nat) (h : i < nodes.length) :
    (ProofBuilder.nodesOverNat nodes k)[i]! =
      (if nodes[i]!.isSome = true ∧ Dafny.IMap.Mem nodes[i]!.get! k then
        some (nodes[i]!.get! k).get! else none) := by
  rw [List.getElem!_eq_getElem _ _
      (by simpa [ProofBuilder.nodesOverNat] using h),
      List.getElem!_eq_getElem _ _ h]
  simp only [ProofBuilder.nodesOverNat, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  cases nodes[i] with
  | none => simp
  | some m => by_cases hm :
               Dafny.IMap.Mem m k <;> simp [hm, Dafny.IMap.get_eq_get!]

theorem keyInNodes_bang {N : Type} (nodes : List (Option (Nat → Option N)))
    (key id : Nat)
    (h : ProofBuilder.KeyInNodes nodes key) (h1 : id < nodes.length)
    (h2 : nodes[id]!.isSome = true) : Dafny.IMap.Mem nodes[id]!.get! key := by
  rw [List.getElem!_eq_getElem _ _ h1] at h2 ⊢
  have := h id h1 h2
  rwa [← Option.get_eq_get! _]

theorem initNode_at_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (key : Nat)
    (h1 : ProofBuilder.TreeOverNatInit EpochMultiviewImplementation.pp
        (AbstractEpochVote.spec (Private := P) (Message := M) (Nonce := Nonce))
        pcall0 (ProofBuilder.mapParams Function_.identity aparams) st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    Dafny.IMap.Mem st.nodes[id]!.get! key ∧
    (st.nodes[id]!.get! key).get! = AbstractEpochVote.initNode := by
  obtain ⟨hk, hn, hi⟩ :=
      initAt_key (Nonce := Nonce) pcall0 aparams crypto codec st key h1
  have hm : Dafny.IMap.Mem st.nodes[id]!.get! key :=
      keyInNodes_bang _ _ _ hn h2.1 h2.2
  refine ⟨hm, ?_⟩
  have hlen : (instSt st key hk).nodes.length = st.nodes.length := by
    simp [instSt, ProofBuilder.nodesOverNat]
  have hget :
      (instSt st key hk).nodes[id]! = some (st.nodes[id]!.get! key).get! := by
    show (ProofBuilder.nodesOverNat st.nodes key)[id]! = _
    rw [nodesOverNat_get _ _ _ h2.1]; simp [h2.2, hm]
  have := (AbstractEpochVote.initNodes_iff _).1 hi.2 id
      ⟨by rw [hlen]; exact h2.1, by rw [hget]; rfl⟩
  rw [hget] at this; exact this

theorem semi_nodes_length {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by
  simp [ProofBuilder.semiInterpretNodes]

theorem semi_nodes_get {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (i : Nat) (h : i < st.nodes.length) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]! =
      (if st.nodes[i]!.isSome =
          true then some (interpretNodeAt st.nodes[i]!.get!) else none) := by
  rw [List.getElem!_eq_getElem _ _
      (by simpa [ProofBuilder.semiInterpretNodes] using h),
      List.getElem!_eq_getElem _ _ h]
  simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
  cases st.nodes[i] <;> simp [interpretNode]

theorem state_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EpochMultiviewAPI.Parameters)) (st : State P)
    (hq : ProofBuilder.Params.HonestQuorum aparams) :
    let spec := AbstractEpochVote.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    ProofBuilder.TransparentSemiReducedConditionsStateAt
      crypto codec interpretExtra interpretNode (Invar pcall0)
      (ProofBuilder.InitAt cparams
        (ProofBuilder.TreeOverNatInit EpochMultiviewImplementation.pp spec
            pcall0 cparams))
      (ProofBuilder.PublicInit (S := AbstractEpochs.sig
          (Codec.Bytes (Nat × M) → AbstractEpochs.PrivateCall (Private P))
          (Private P) (Message M)) aparams
        AbstractEpochs.Init)
      (ProofBuilder.TreeOverNatQueryTickOk spec)
      (fun _ => True)
      st := by
  intro spec cparams
  refine ⟨fun hi' => ?_, fun _ => trivial⟩
  have hinit := hi'.2.2
  have hK := fun e => initAt_key (Nonce := Nonce) pcall0 aparams crypto
      codec st e hinit
  have hN :=
      fun id e h => initNode_at_key (Nonce := Nonce) pcall0 aparams crypto codec
      st id e hinit h
  have hKS : KeysInState st.extra := fun e => (hK e).1
  have hKN : KeysInNodes st.nodes := fun id e h => (hN id e h).1
  obtain ⟨hk0, -, hI0⟩ := hK 0
  obtain ⟨hpin, -⟩ := hI0
  have hHQ : HonestQuorum st.nodes :=
    ProofBuilder.Params.HonestQuorum.of_honestNodes_eq
      (hi'.1.trans (ProofBuilder.honestNodes_mapParams _ _)) hq
  refine ⟨⟨hKS, hKN, hHQ⟩, ?_⟩
  set x0 := (Dafny.IMap.get st.extra 0 hk0).params with hx0
  have hrec : ∀ (i : Nat) (a : EpochMultiviewAPI.Parameters),
      aparams[i]! = some a → x0.view = 0 ∧ x0.duration0 = a.duration0 := by
    intro i a ha
    have hn : HonestNode
        (JoinNetwork.computeParams cparams EpochMultiviewImplementation.pp 0) i
        (EpochMultiviewImplementation.pp 0 a) := by
      rw
        [show cparams = aparams from ProofBuilder.Params.mapParams_identity
          aparams,
        ProofBuilder.Params.computeParams_map, honestNode_map]
      exact ⟨a, honestNode_iff_getElem!.2 ha, rfl⟩
    have this : (EpochMultiviewImplementation.pp 0 a).toPublicParameters = x0 :=
        hpin i _ hn
    have h1 := congrArg EpochVoteAPI.PublicParameters.view this
    have h2 := congrArg EpochVoteAPI.PublicParameters.duration0 this
    exact ⟨h1.symm, h2.symm⟩
  refine ⟨fun i a ha => ?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨-, hd⟩ := hrec i a (honestNode_iff_getElem!.1 ha)
    show a.toPublicParameters = interpretParams st
    simp only [interpretParams, hk0, ← hx0]
    exact EpochMultiviewAPI.PublicParameters.ext hd.symm
  · rw [AbstractEpochs.initNodes_iff]
    intro id ⟨hid, hs⟩
    have hid' : id < st.nodes.length := by
      simp only [ProofBuilder.semiInterpretStateExtra] at hid
      rwa [semi_nodes_length codec st] at hid
    simp only [ProofBuilder.semiInterpretStateExtra] at hs ⊢
    rw [semi_nodes_get codec st id hid'] at hs ⊢
    have hs' : st.nodes[id]!.isSome = true := by
      by_contra hc
      simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hs
    simp only [hs', ↓reduceIte, Option.get!_some]
    have hn := fun e => hN id e ⟨hid', hs'⟩
    simp only [interpretNodeAt, AbstractEpochs.initNode,
        AbstractEpochs.Node.mk.injEq]
    constructor
    · ext e; simp [votedOf, (hn e).2, AbstractEpochVote.initNode]
    · ext ⟨e, pay⟩
      simp [countedOf, (hn e).2, AbstractEpochVote.initNode,
        Dafny.Map.mem_values, Dafny.Map.empty]
  · show certsOf st = {0}
    ext x
    simp only [certsOf, Set.mem_union, Set.mem_singleton_iff, Set.mem_image,
        Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨e, ⟨_, id, hid, hs, _, hc⟩, rfl⟩)
      · exact h
      · rw [(hN id e ⟨hid, hs⟩).2]
            at hc; simp [AbstractEpochVote.initNode, AbstractEpochVote.Node.cert,
              Quorum.supermajority, show (Dafny.Map.empty : Dafny.Map NodeID
                Runtime.Message).size = 0 from rfl] at hc
    · intro h; exact Or.inl h
  · intro e
    obtain ⟨hk, _, hI⟩ := hK e
    exact AbstractEpochVote.castOf_init _ hI.2

theorem inst_query {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (key : Nat) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    ∃ hk : Dafny.IMap.Mem st.extra key, Dafny.IMap.Mem st.nodes[id]!.get! key ∧
      (instSt st key hk).nodes.length = st.nodes.length ∧
      (instSt st key hk).nodes[id]! = some (st.nodes[id]!.get! key).get! ∧
      AbstractEpochVote.QueryValid (pcall0 (JoinProgram.codecAt codec key))
        (JoinProgram.codecAt codec key) (instSt st key hk) id
        (JoinProgram.eventFor key codec.dec evt) (qy.fn key) := by
  obtain ⟨hKS, hKN, _⟩ := h1
  have hm : Dafny.IMap.Mem st.nodes[id]!.get! key := hKN id key h3
  obtain ⟨hk, hq⟩ := h2 key
  refine ⟨hk, hm, ?_, ?_, hq⟩
  · simp [instSt, ProofBuilder.nodesOverNat]
  · show (ProofBuilder.nodesOverNat st.nodes key)[id]! = _
    rw [nodesOverNat_get _ _ _ h3.1]; simp [h3.2, hm]

theorem inst_nodes {P : Type} (st : State P) (key : Nat) (h : InvarAt st) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      (instSt st key hk).nodes.length = st.nodes.length ∧
      (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
        Dafny.IMap.Mem st.nodes[i]!.get! key) ∧
      (∀ i : Nat, i < st.nodes.length → (instSt st key hk).nodes[i]! =
          (if st.nodes[i]!.isSome =
              true then some (st.nodes[i]!.get! key).get! else none)) := by
  obtain ⟨hKS, hKN, _⟩ := h
  refine ⟨hKS key, by simp [instSt, ProofBuilder.nodesOverNat],
                       fun i hi => hKN i key hi,
    fun i hi => ?_⟩
  show (ProofBuilder.nodesOverNat st.nodes key)[i]! = _
  rw [nodesOverNat_get _ _ _ hi]
  by_cases hs : st.nodes[i]!.isSome = true
  · simp [hs, hKN i key ⟨hi, hs⟩]
  · simp [hs]

theorem ite_true_ {T : Type} [Inhabited T] {nodes : List (Option T)}
    {id : Nat} {f : T → Prop} (h : ifHonest nodes id f True)
    (hc : id < nodes.length ∧ nodes[id]!.isSome = true) :
    f nodes[id]!.get! := by
  rw [ifHonest_eq_ite_get!] at h
  split at h
  · exact h
  · contradiction

theorem leafCheck_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codeck : Codec.Bytes M)
    (stk : AbstractEpochVote.State P) (id : NodeID)
    (evtk : Event) (q : EpochVoteAPI.Query)
    (h1 : id < stk.nodes.length ∧ stk.nodes[id]!.isSome = true)
    (h2 : AbstractEpochVote.QueryValid (pcall0 codeck) codeck stk id evtk q) :
    ∀ (cp : EpochVoteAPI.CheckPayloadQ) (pf : ViewProof),
      (q.checkReceivedMessage cp pf () = true ↔ LeafCheck pcall0 codeck
          stk.extra.priv cp pf) := by
  intro cp pf
  exact (ite_true_ h2 h1).2.2.2.1 cp pf

theorem leafCertificate_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codeck : Codec.Bytes M)
    (stk : AbstractEpochVote.State P) (id : NodeID)
    (evtk : Event) (q : EpochVoteAPI.Query)
    (h1 : id < stk.nodes.length ∧ stk.nodes[id]!.isSome = true)
    (h2 : AbstractEpochVote.QueryValid (pcall0 codeck) codeck stk id evtk q) :
    ∀ cp : EpochVoteAPI.CheckPayloadQ, q.nowCertificate cp () =
        (match evtk with
         | .message msg sigs => leafCertificate pcall0 codeck
             stk.extra.priv cp id msg sigs
         | _ => none) ∧
      (match evtk with
       | .message msg sigs =>
         ((leafCertificate pcall0 codeck stk.extra.priv cp id msg sigs).isSome =
           true ↔ LeafCertConds (pcall0 codeck) stk.extra stk.nodes.length
             stk.nodes[id]!.get! cp msg sigs)
       | _ => True) := by
  intro cp
  have hc := (ite_true_ h2 h1).2.2.2.2.2.2.2.2.2.2.2 cp
  cases evtk with
  | message msg sigs =>
    exact ⟨hc.1, by have h := hc.2.1; rw [hc.1] at h; exact h⟩
  | interrupt => exact ⟨hc.1, trivial⟩
  | timeout t => exact ⟨hc.1, trivial⟩

theorem maxVoted_matches (qy : Query) (node : Node) (bound : Nat)
    (h : ∀ e : Nat, ((qy.fn e).voted () = true ↔ e ∈ votedOf node)) :
    EpochMultiviewImplementation.maxVotedHelper qy bound =
      AbstractEpochs.maxVotedOf (interpretNodeAt node) bound := by
  induction bound with
  | zero =>
    rw [EpochMultiviewImplementation.maxVotedHelper.eq_def,
        AbstractEpochs.maxVotedOf.eq_def]
    by_cases hv : (qy.fn 0).voted () = true
    · have := (h 0).1 hv; simp [hv, interpretNodeAt, this]
    · have : 0 ∉ votedOf node := fun hc => hv ((h 0).2 hc)
      simp [hv, interpretNodeAt, this]
  | succ n ih =>
    rw [EpochMultiviewImplementation.maxVotedHelper.eq_def,
        AbstractEpochs.maxVotedOf.eq_def]
    by_cases hv : (qy.fn (n + 1)).voted () = true
    · have := (h (n + 1)).1 hv; simp [hv, interpretNodeAt, this]
    · have : n + 1 ∉ votedOf node := fun hc => hv ((h (n + 1)).2 hc)
      simp [hv, interpretNodeAt, this, ih]

theorem decodeSummaries_match (recs : AbstractEpochs.Records)
    (pays : List Runtime.Message) (h1 : pays.length = recs.length)
    (h2 : ∀ i : Nat, i < recs.length → pays[i]! = recs[i]!.2) :
    AbstractEpochs.decodeSummaries recs =
      EpochMultiviewImplementation.decodeSummaries pays := by
  induction recs generalizing pays with
  | nil =>
    have : pays = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
    subst this
    rw [AbstractEpochs.decodeSummaries.eq_def,
        EpochMultiviewImplementation.decodeSummaries.eq_def]
    simp
  | cons r rs ih =>
    cases pays with
    | nil => simp at h1
    | cons p ps =>
      have h1' : ps.length = rs.length := by simpa using h1
      have hp : p = r.2 := by
        have := h2 0 (by simp)
        rwa [List.getElem!_eq_getElem _ _ (by simp), List.getElem!_eq_getElem _
            _ (by simp)] at this
      have ht := ih ps (by simpa using h1) (fun i hi => by
        have := h2 (i + 1) (by simp; omega)
        rw [List.getElem!_eq_getElem _ _ (by simp; omega),
            List.getElem!_eq_getElem _ _ (by simp; omega)] at this
        rw [List.getElem!_eq_getElem _ _ (by omega),
            List.getElem!_eq_getElem _ _ hi]
        simpa using this)
      rw [AbstractEpochs.decodeSummaries.eq_def,
          EpochMultiviewImplementation.decodeSummaries.eq_def]
      simp [hp, ht]

theorem query_voted_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let iface := EpochMultiviewImplementation.interface codec evt qy
    let node := interpretNodeAt st.nodes[id]!.get!
    (∀ e : Nat, (iface.voted e = true ↔ e ∈ node.voted)) ∧
    (∀ bound : Nat, iface.maxVoted bound = AbstractEpochs.maxVotedOf
        node bound) := by
  intro iface node
  have hv :
      ∀ e, ((qy.fn e).voted () = true ↔ e ∈ votedOf st.nodes[id]!.get!) := by
    intro e
    obtain ⟨hk, hm, hlen, hn, hq⟩ :=
        inst_query pcall0 cparams crypto codec st id evt qy e h1 h2 h3
    have hq' := (ite_true_ hq ⟨by rw [hlen]; exact h3.1, by rw [hn]; rfl⟩).1
    rw [hn] at hq'
    rw [hq']
    simp [votedOf, hm]
  exact ⟨fun e => hv e, fun b => maxVoted_matches qy _ b hv⟩

theorem query_checkAt {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (cp : EpochMultiviewAPI.CheckPayloadAtQ) (e : Nat)
    (pf : ViewProof) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    (EpochMultiviewImplementation.checkEpochHelper qy cp e pf () = true ↔
      CheckAt pcall0 codec (interpretPrivate st) cp e pf) ∧
    (e > 0 → EpochMultiviewImplementation.checkEpochHelper qy cp e pf () =
        (qy.fn (e - 1)).checkReceivedMessage
          (EpochMultiviewImplementation.at_ cp (e - 1)) pf ()) := by
  by_cases he : e = 0
  · subst he
    refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
    simp [EpochMultiviewImplementation.checkEpochHelper, CheckAt]
  · obtain ⟨hk, _, hlen, hn, hq⟩ :=
      inst_query pcall0 cparams crypto codec st id evt qy (e - 1) h1 h2 h3
    have hc := leafCheck_local pcall0 crypto _ _ id _ _
      ⟨by rw [hlen]; exact h3.1, by rw [hn]; rfl⟩ hq
    have hce : EpochMultiviewImplementation.checkEpochHelper qy cp e pf =
        (qy.fn (e - 1)).checkReceivedMessage
          (EpochMultiviewImplementation.at_ cp (e - 1)) pf := by
      simp [EpochMultiviewImplementation.checkEpochHelper, he]
    refine ⟨?_, fun _ => by rw [hce]⟩
    rw [hce, hc]
    simp only [CheckAt, he, ↓reduceIte]
    constructor
    · intro hl; exact ⟨hk, hl⟩
    · rintro ⟨_, hl⟩; exact hl

theorem merge_match (r : Option AbstractEpochs.Records) :
    (match (if r.isNone = true then none else
        some (Dafny.Seq.gen r.get!.length (fun i : Fin r.get!.length =>
                                     r.get![i].2))) with
     | none => none
     | some pays =>
       match EpochMultiviewImplementation.decodeSummaries pays with
       | none => none
       | some ss => some (SummaryCodec.merge ss)) =
    (if r.isNone = true then none else
      if (AbstractEpochs.decodeSummaries r.get!).isNone = true then none
      else some (SummaryCodec.merge
            (AbstractEpochs.decodeSummaries r.get!).get!)) := by
  cases r with
  | none => rfl
  | some recs =>
    show (match EpochMultiviewImplementation.decodeSummaries
        (Dafny.Seq.gen recs.length (fun i : Fin recs.length => recs[i].2)) with
      | none => none
      | some ss => some (SummaryCodec.merge ss)) =
      (if (AbstractEpochs.decodeSummaries recs).isNone = true then none
       else some
                                                                    (SummaryCodec.merge (AbstractEpochs.decodeSummaries recs).get!))
    rw [← decodeSummaries_match recs
      (Dafny.Seq.gen recs.length (fun i : Fin recs.length => recs[i].2))
        (by simp) (fun i hi => by
        rw [List.getElem!_eq_getElem _ _ (by simpa using hi),
            List.getElem!_eq_getElem _ _ hi]; simp)]
    cases AbstractEpochs.decodeSummaries recs <;> rfl

theorem query_merge_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (e : Nat) (pf : ViewProof) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    EpochMultiviewImplementation.mergeHelper qy e pf =
      AbstractEpochs.mergeOf (interpretPrivateCall pcall0 codec)
        (interpretPrivate st) e pf := by
  by_cases he : e = 0
  · subst he; simp
        [EpochMultiviewImplementation.mergeHelper, AbstractEpochs.mergeOf]
  · obtain ⟨hk, _, hlen, hn, hq⟩ :=
      inst_query pcall0 cparams crypto codec st id evt qy (e - 1) h1 h2 h3
    have hp :=
        (ite_true_ hq ⟨by rw [hlen]; exact h3.1, by rw [hn]; rfl⟩).2.2.1 pf
    have hr : privateRecords pcall0 codec (interpretPrivate st) e pf =
        (pcall0 (JoinProgram.codecAt codec (e - 1))).records
          (instSt st (e - 1) hk).extra.priv pf := by
      simp [privateRecords, he, interpretPrivate, hk]; rfl
    simp only [EpochMultiviewImplementation.mergeHelper, AbstractEpochs.mergeOf,
        he, ↓reduceIte]
    show _ =
        (if (privateRecords pcall0 codec (interpretPrivate st) e pf).isNone =
        true then none else
        if (AbstractEpochs.decodeSummaries
          (privateRecords pcall0 codec (interpretPrivate st) e
              pf).get!).isNone = true then none
        else some (SummaryCodec.merge (AbstractEpochs.decodeSummaries
          (privateRecords pcall0 codec (interpretPrivate st) e pf).get!).get!))
    rw [hr, hp]
    exact merge_match _

theorem query_nowVote_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (cp : EpochMultiviewAPI.CheckPayloadAtQ) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    EpochMultiviewImplementation.nowVoteHelper codec evt qy cp =
      (match evt with
       | .message msg sigs =>
         if (codec.dec msg).isSome = true then
           amplifiesOf pcall0 codec (interpretPrivate st) cp id msg sigs
         else
           none
       | _ => none) := by
  cases evt with
  | message msg sigs =>
    show EpochMultiviewImplementation.nowVoteHelper codec
      (.message msg sigs) qy cp =
      (if (codec.dec msg).isSome = true then
        amplifiesOf pcall0 codec (interpretPrivate st) cp id msg sigs else none)
    unfold EpochMultiviewImplementation.nowVoteHelper
    cases hd : codec.dec msg with
    | none => simp [hd]
    | some r =>
      simp only [Option.isSome_some, ↓reduceIte, hd]
      obtain ⟨hk, hm, hlen, hn, hq⟩ :=
        inst_query pcall0 cparams crypto codec st id (.message msg sigs)
          qy r.1 h1 h2 h3
      have hv :=
        (ite_true_ hq ⟨by rw [hlen]; exact h3.1, by rw [hn]; rfl⟩).2.2.2.2.2.1
        (EpochMultiviewImplementation.at_ cp r.1)
      have hev : JoinProgram.eventFor r.1 codec.dec (.message msg sigs) =
          .message msg sigs := by simp [JoinProgram.eventFor, hd]
      rw [hev, hn] at hv
      simp only [AbstractEpochVote.NowVoteOkAt, Option.get!_some] at hv
      rw [hlen] at hv
      unfold amplifiesOf
      simp only [hd]
      have hiff :
          (qy.fn r.1).nowVote (EpochMultiviewImplementation.at_ cp r.1) () =
          true ↔
          ∃ h : Dafny.IMap.Mem (interpretPrivate st).extra r.1,
            id < (interpretPrivate st).nodes.length ∧
            (interpretPrivate st).nodes[id]!.isSome = true ∧
            Dafny.IMap.Mem (interpretPrivate st).nodes[id]!.get! r.1 ∧
            LeafAmplifies (pcall0 (JoinProgram.codecAt codec r.1))
              (Dafny.IMap.get (interpretPrivate st).extra r.1 h)
              (interpretPrivate st).nodes.length
                ((interpretPrivate st).nodes[id]!.get! r.1).get!
              (EpochMultiviewImplementation.at_ cp r.1) msg sigs := by
        rw [hv]
        constructor
        · intro hx; exact ⟨hk, h3.1, h3.2, hm, hx⟩
        · rintro ⟨_, _, _, _, hx⟩; exact hx
      by_cases hc :
          (qy.fn r.1).nowVote (EpochMultiviewImplementation.at_ cp r.1) () =
          true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _
            (eq_true (hiff.1 hc))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (hiff.2 h)))]
  | _ => rfl

theorem castOf_get {P : Type} (st : State P) (e : Nat)
    (hk : Dafny.IMap.Mem st.extra e) :
    castOf st e = AbstractEpochVote.castOf (instSt st e hk).nodes := rfl

theorem inst_some_of {P : Type} (st : State P) (k : Nat)
    (hk : Dafny.IMap.Mem st.extra k)
    (h : InvarAt st) (j : Nat) (hj : j < st.nodes.length)
    (hs : st.nodes[j]!.isSome = true) :
    (instSt st k hk).nodes[j]! = some (st.nodes[j]!.get! k).get! := by
  show (ProofBuilder.nodesOverNat st.nodes k)[j]! = _
  rw [nodesOverNat_get _ _ _ hj]; simp [hs, h.2.1 j k ⟨hj, hs⟩]

theorem semi_some_iff {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (j : Nat) (hj : j < st.nodes.length) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[j]!.isSome = true ↔
      st.nodes[j]!.isSome = true := by
  rw [semi_nodes_get codec st j hj]; split <;> simp_all

theorem privateRecords_at {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (st : State P) (e : Nat) (pf : ViewProof)
    (he : e ≠ 0) (hk : Dafny.IMap.Mem st.extra (e - 1)) :
    privateRecords pcall0 codec (interpretPrivate st) e pf =
      (pcall0 (JoinProgram.codecAt codec (e - 1))).records
        (instSt st (e - 1) hk).extra.priv pf := by
  simp [privateRecords, he, interpretPrivate, hk]; rfl

theorem query_checkSecure_one {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (ast : AbstractEpochs.State (Private P))
    (cp : EpochMultiviewAPI.CheckPayloadAtQ) (e : Nat)
    (pf : ViewProof) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : ast = ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st)
    (h5 : e > 0)
    (h6 : CheckAt pcall0 codec (interpretPrivate st) cp e pf) :
    let recs := privateRecords pcall0 codec (interpretPrivate st) e pf
    recs.isSome = true ∧
    Quorum.supermajority ast.nodes.length
      (AbstractEpochs.voters recs.get!).card = true ∧
    (∀ i : Nat, i < recs.get!.length → recs.get![i]!.1 < ast.nodes.length ∧
        cp (e - 1) recs.get![i]!.2 () = true) ∧
    AbstractEpochs.RecordsAuthentic ast (e - 1) recs.get! := by
  subst h4
  have he : e ≠ 0 := by omega
  obtain ⟨hk, _, hlen, hn, hq⟩ :=
    inst_query pcall0 cparams crypto codec st id evt qy (e - 1) h1 h2 h3
  have hq' := ite_true_ hq ⟨by rw [hlen]; exact h3.1, by rw [hn]; rfl⟩
  have hc :=
      query_checkAt pcall0 cparams crypto codec st id evt qy cp e pf h1 h2 h3
  have hchk : (qy.fn (e - 1)).checkReceivedMessage
      (EpochMultiviewImplementation.at_ cp (e - 1)) pf
      () = true := by rw [← hc.2 h5]; exact hc.1.2 h6
  obtain ⟨c1, c2, c3, c4⟩ := hq'.2.2.2.2.2.2.2.2.2.2.1 _ pf hchk
  replace c4 := (AbstractEpochVote.recordsAuthentic_iff _ _).1 c4
  simp only [privateRecords_at pcall0 codec st e pf he hk]
  have hal :
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).nodes.length = st.nodes.length := semi_nodes_length codec st
  rw [hlen] at c2 c3
  refine ⟨c1, ?_, fun i hi => ⟨by rw [hal]; exact (c3 i hi).1, (c3 i hi).2⟩,
    (AbstractEpochs.recordsAuthentic_iff _ _ _).2 ?_⟩
  · rw [hal]; exact c2
  · intro i ⟨hi, hj, hs⟩
    rw [hal] at hj
    have hs' := (semi_some_iff codec st _ hj).1 hs
    have := c4 i
        ⟨hi, by rw [hlen]; exact hj, by
                 rw [inst_some_of st _ hk h1 _ hj hs']; rfl⟩
    show _ ∈ castOf st (e - 1) ∧ (castOf st (e - 1)).get! _ = _
    rw [castOf_get st (e - 1) hk]
    exact this

theorem query_checkSecure {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    AbstractEpochs.CheckSecure (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) := by
  intro cp e pf hchk
  have hchk' : CheckAt pcall0 codec (interpretPrivate st) cp e pf := hchk
  split
  · rename_i he; subst he
    simpa [CheckAt] using hchk'
  next he =>
    exact query_checkSecure_one pcall0 cparams crypto codec st id evt qy _ cp e
      pf h1 h2 h3 rfl (by omega) hchk'

theorem query_check_monotone {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    AbstractEpochs.CheckMonotonicInPayload (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) ∧
    AbstractEpochs.CheckEpochZero (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) := by
  refine ⟨fun cp cp' e pf ⟨hc, hmono⟩ => ?_, fun cp => ?_⟩
  · show CheckAt pcall0 codec (interpretPrivate st) cp' e pf
    have hc' : CheckAt pcall0 codec (interpretPrivate st) cp e pf := hc
    unfold CheckAt at hc' ⊢
    by_cases he : e = 0
    · simp only [he, ↓reduceIte] at hc' ⊢; exact hc'
    · simp only [he, ↓reduceIte] at hc' ⊢
      obtain ⟨hk, hl⟩ := hc'
      refine ⟨hk, ?_⟩
      obtain ⟨_, _, hlen, hn, hq⟩ :=
        inst_query pcall0 cparams crypto codec st id evt qy (e - 1) h1 h2 h3
      have hmon :=
          (ite_true_ hq ⟨by rw [hlen]; exact h3.1, by rw [hn]; rfl⟩).2.2.2.2.1
      exact hmon (EpochMultiviewImplementation.at_ cp (e - 1))
        (EpochMultiviewImplementation.at_ cp' (e - 1)) pf
          ⟨hl, fun pay hp => hmono (e - 1) pay hp⟩
  · show CheckAt pcall0 codec (interpretPrivate st) cp 0 ByteArray.empty
    simp [CheckAt]

def shift (V : Finset Nat) : Finset Nat :=
  (V.filter (fun v => v > 0)).image (fun v => v - 1)

theorem shift_card (V : Finset Nat) : (shift V).card = (V \ {0}).card := by
  unfold shift
  rw [Finset.card_image_of_injOn]
  · congr 1; ext v; simp; omega
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    simp only at hab; omega

theorem meets_partition (p : Partition.T) (V : Finset Nat)
    (h1 : ∀ v, v ∈ V → v < p.length)
    (h2 : V.card + Partition.count p > p.length) :
    ∃ i : Nat, i ∈ V ∧ i < p.length ∧ p[i]! = true := by
  induction p generalizing V with
  | nil =>
    have : V = ∅ := by
      ext v; simp only [Finset.notMem_empty, iff_false]; intro hv;
          have := h1 v hv; simp at this
    subst this; simp [Partition.count_nil] at h2
  | cons a l ih =>
    by_cases h0 : a = true ∧ 0 ∈ V
    · exact ⟨0, h0.2, by simp,
        by simp [h0.1]⟩
    · rw [Partition.count_cons] at h2
      have hsc := shift_card V
      have hsub : (V \ {0}).card ≥ V.card - 1 := by
        rw [Finset.sdiff_singleton_eq_erase]; exact
            Finset.pred_card_le_card_erase
      have hsub' : a = true → (V \ {0}).card = V.card := by
        intro ha
        have : 0 ∉ V := fun h => h0 ⟨ha, h⟩
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem this]
      have hV' : ∀ v, v ∈ shift V → v < l.length := by
        intro v hv
        simp only [shift, Finset.mem_image, Finset.mem_filter] at hv
        obtain ⟨w, ⟨hw, hw0⟩, rfl⟩ := hv
        have := h1 w hw; simp at this; omega
      have hc : (shift V).card + Partition.count l > l.length := by
        simp only [List.length_cons] at h2
        cases a
        · simp at h2; omega
        · have := hsub' rfl; simp at h2; omega
      obtain ⟨i, hi, hil, hp⟩ := ih (shift V) hV' hc
      refine ⟨i + 1, ?_, by simp; omega, ?_⟩
      · simp only [shift, Finset.mem_image, Finset.mem_filter] at hi
        obtain ⟨w, ⟨hw, hw0⟩, hwi⟩ := hi
        have : w = i + 1 := by omega
        rw [← this]; exact hw
      · rw [List.getElem!_eq_getElem _ _ (by simp; omega)]
        rw [List.getElem!_eq_getElem _ _ hil] at hp
        simpa using hp

theorem honestPart_some (nodes : List (Option Node)) (h : Nat)
    (hl : h < nodes.length)
    (hp : (honestPart nodes)[h]! = true) : nodes[h]!.isSome = true := by
  rw [List.getElem!_eq_getElem _ _ (by simpa [honestPart] using hl)] at hp
  rw [List.getElem!_eq_getElem _ _ hl]
  simpa [honestPart] using hp

theorem query_amplifiesAuthentic {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    AbstractEpochs.AmplifiesAuthentic (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) id := by
  intro cp msg sigs hsome
  have hA :
      (amplifiesOf pcall0 codec (interpretPrivate st) cp id msg sigs).isSome =
      true := hsome
  show AbstractEpochs.HonestCastAt _
      (amplifiesOf pcall0 codec (interpretPrivate st) cp id msg sigs).get!
  unfold amplifiesOf at hA ⊢
  cases hd : codec.dec msg with
  | none => simp [hd] at hA
  | some r =>
    simp only [hd] at hA ⊢
    split at hA
    next hcond =>
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Option.get!_some]
      obtain ⟨hk, _, _, _, hamp⟩ := hcond
      obtain ⟨_, hvs, hvnot, _, hsup⟩ := hamp
      obtain ⟨hk', _, hlen, hn, hq⟩ :=
        inst_query pcall0 cparams crypto codec st id evt qy r.1 h1 h2 h3
      have hq' := ite_true_ hq ⟨by rw [hlen]; exact h3.1, by rw [hn]; rfl⟩
      have VA := hq'.2.2.2.2.2.2.1
      have VSA := hq'.2.2.2.2.2.2.2.1
      have VL := hq'.2.2.2.2.2.2.2.2.1
      have VL2 := hq'.2.2.2.2.2.2.2.2.2.1
      simp only [AbstractEpochVote.votesAuthentic_iff,
          AbstractEpochVote.voteAuthentic_iff] at VSA VA
      rw [hn] at VSA VL
      simp only [Option.get!_some] at VSA VL
      rw [hlen] at VSA VL VL2 VA
      simp only [interpretPrivate] at hk hvs hvnot hsup
      set n := (st.nodes[id]!.get! r.1).get! with hn_def
      set v := ((pcall0 (JoinProgram.codecAt codec r.1)).vote
        (Dafny.IMap.get st.extra r.1 hk).priv msg sigs).get! with hv_def
      have hv1 : v.1 < st.nodes.length := VL2 msg sigs hvs
      let V : Finset Nat := insert v.1 n.votes.keys
      have hVc : V.card = n.votes.size + 1 := by
        rw [Finset.card_insert_of_notMem
            (by rw [Dafny.Map.mem_keys]; exact hvnot)]
        rfl
      have hVl : ∀ x, x ∈ V → x < (honestPart st.nodes).length := by
        intro x hx
        simp only [honestPart, List.length_map]
        rcases Finset.mem_insert.1 hx with h | h
        · rw [h]; exact hv1
        · exact VL x ((Dafny.Map.mem_keys _ _).1 h)
      have hHQ := h1.2.2
      unfold HonestQuorum Quorum.supermajority at hHQ
      unfold Quorum.superminority at hsup
      have hcnt : V.card + Partition.count (honestPart st.nodes) >
          (honestPart st.nodes).length := by
        have hHPl : (honestPart st.nodes).length =
            st.nodes.length := by simp [honestPart]
        rw [hHPl, hVc]
        simp only [decide_eq_true_eq] at hHQ hsup
        omega
      obtain ⟨h, hV, hlt, hp⟩ := meets_partition _ V hVl hcnt
      simp only [honestPart, List.length_map] at hlt
      have hs := honestPart_some st.nodes h hlt hp
      have hcast : h ∈ AbstractEpochVote.castOf (instSt st r.1 hk').nodes := by
        rcases Finset.mem_insert.1 hV with he | he
        · rw [he]
          have hs1 : st.nodes[v.1]!.isSome = true := he ▸ hs
          have hsv : (instSt st r.1 hk').nodes[v.1]!.isSome = true := by
            rw [inst_some_of st _ hk' h1 _ hv1 hs1]; rfl
          exact (VA msg sigs hvs ⟨hv1, hsv⟩).1
        · have hmem := (Dafny.Map.mem_keys _ _).1 he
          exact (VSA h
              ⟨hmem, hlt, by rw [inst_some_of st _ hk' h1 _ hlt hs]; rfl⟩).1
      refine (AbstractEpochs.honestCastAt_iff _ _).2 ⟨h, ?_, ?_, ?_⟩
      · show h < (ProofBuilder.semiInterpretNodes interpretNode codec st).length
        rw [semi_nodes_length]; exact hlt
      · exact (semi_some_iff codec st h hlt).2 hs
      · exact hcast
    · simp at hA

theorem map_get_bang_mem_values {K V : Type} [DecidableEq K]
    [DecidableEq V] [Inhabited V]
    (m : Dafny.Map K V) (k : K) (h : k ∈ m) : m.get! k ∈ m.values := by
  rw [Dafny.Map.mem_values]
  refine ⟨k, ?_⟩
  have := (Dafny.Map.mem_iff_get?_isSome m k).1 h
  unfold Dafny.Map.get!
  cases hg : m.get? k with
  | none => simp [hg] at this
  | some v => rfl

theorem query_nowCertificate_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (cp : EpochMultiviewAPI.CheckPayloadAtQ) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    AbstractEpochs.NowCertificateOkAt codec (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) id evt
      (interpretNodeAt st.nodes[id]!.get!) cp
      (EpochMultiviewImplementation.nowCertificateHelper codec evt qy cp) := by
  cases evt with
  | message msg sigs =>
    cases hd : codec.dec msg with
    | none =>
      have hnc : EpochMultiviewImplementation.nowCertificateHelper codec
          (.message msg sigs) qy cp = none := by
        simp [EpochMultiviewImplementation.nowCertificateHelper, hd]
      rw [hnc]
      refine ⟨?_, fun h => by simp at h, fun h => by simp at h⟩
      show none =
          certificateOf pcall0 codec (interpretPrivate st) cp id msg sigs
      simp [certificateOf, hd]
    | some r =>
      obtain ⟨hk, hm, hlen, hn, hq⟩ :=
        inst_query pcall0 cparams crypto codec st id (.message msg sigs)
          qy r.1 h1 h2 h3
      have hev : JoinProgram.eventFor r.1 codec.dec (.message msg sigs) =
          .message msg sigs := by simp [JoinProgram.eventFor, hd]
      rw [hev] at hq
      have hhon : id < (instSt st r.1 hk).nodes.length ∧
          (instSt st r.1 hk).nodes[id]!.isSome = true :=
        ⟨by rw [hlen]; exact h3.1, by rw [hn]; rfl⟩
      have hLC :
          (qy.fn r.1).nowCertificate (EpochMultiviewImplementation.at_ cp r.1)
          () = leafCertificate pcall0 (JoinProgram.codecAt codec r.1)
            (Dafny.IMap.get st.extra r.1 hk).priv
            (EpochMultiviewImplementation.at_ cp r.1) id msg sigs :=
        (leafCertificate_local pcall0 crypto _ _ id _ _ hhon hq
          (EpochMultiviewImplementation.at_ cp r.1)).1
      have hq' := ite_true_ hq hhon
      have hnow : ((qy.fn r.1).nowCertificate
            (EpochMultiviewImplementation.at_ cp r.1) ()).isSome = true ∧
          (∀ src, src ∈ ((st.nodes[id]!.get! r.1).get!).votes →
            EpochMultiviewImplementation.at_ cp r.1
              (((st.nodes[id]!.get! r.1).get!).votes.get! src) () = true) →
          (pcall0 (JoinProgram.codecAt codec r.1)).Check
            (Dafny.IMap.get st.extra r.1 hk).priv
            (EpochMultiviewImplementation.at_ cp r.1)
            ((qy.fn r.1).nowCertificate
                (EpochMultiviewImplementation.at_ cp r.1) ()).get! := by
        have := (hq'.2.2.2.2.2.2.2.2.2.2.2
            (EpochMultiviewImplementation.at_ cp r.1)).2.2
        rw [hn] at this; exact this
      have hca :
          AbstractEpochs.certificateAt (interpretPrivateCall pcall0 codec)
          (interpretPrivate st) cp id (.message msg sigs) =
          (if
           ((qy.fn r.1).nowCertificate (EpochMultiviewImplementation.at_ cp r.1)
           ()).isSome = true
           then some (r.1 + 1,
             ((qy.fn r.1).nowCertificate
                 (EpochMultiviewImplementation.at_ cp r.1) ()).get!)
           else none) := by
        show certificateOf pcall0 codec (interpretPrivate st) cp id msg sigs = _
        rw [hLC]
        simp only [certificateOf, hd]
        simp
            only [show Dafny.IMap.Mem (interpretPrivate st).extra r.1 from
                   hk, ↓reduceDIte]
        rfl
      unfold AbstractEpochs.NowCertificateOkAt
      have hextra : (ProofBuilder.semiInterpretStateExtra codec
          interpretExtra interpretNode
          st).extra.priv = interpretPrivate st := rfl
      rw [hextra, hca]
      cases hQ :
          (qy.fn r.1).nowCertificate (EpochMultiviewImplementation.at_ cp r.1)
          () with
      | none =>
        have hnc : EpochMultiviewImplementation.nowCertificateHelper codec
            (.message msg sigs) qy cp = none := by
          simp [EpochMultiviewImplementation.nowCertificateHelper, hd, hQ]
        rw [hnc]; simp
      | some c =>
        have hnc : EpochMultiviewImplementation.nowCertificateHelper codec
            (.message msg sigs) qy cp = some (r.1 + 1, c) := by
          simp [EpochMultiviewImplementation.nowCertificateHelper, hd, hQ]
        rw [hnc]
        rw [hQ] at hnow
        refine
            ⟨by simp, fun _ => ⟨by simp [hd], by simp, ?_⟩,
                 fun ⟨_, _, hacc⟩ => ?_⟩
        · show privateInstance codec msg = _
          simp [privateInstance, hd]
        · show CheckAt pcall0 codec (interpretPrivate st) cp (r.1 + 1) c
          simp only [Option.get!_some, Nat.add_sub_cancel] at hacc
          simp only [CheckAt, Nat.add_one_ne_zero, ↓reduceIte,
              Nat.add_sub_cancel]
          refine ⟨hk, ?_⟩
          have := hnow ⟨rfl, fun src hsrc => ?_⟩
          · exact this
          · apply hacc
            refine ⟨r.1, _, ⟨hm, map_get_bang_mem_values _ _ hsrc⟩, rfl⟩
  | interrupt =>
    refine ⟨rfl, fun h => by simp [EpochMultiviewImplementation.nowCertificateHelper] at h,
      fun h => by simp [EpochMultiviewImplementation.nowCertificateHelper] at h⟩
  | timeout t =>
    refine ⟨rfl, fun h => by simp [EpochMultiviewImplementation.nowCertificateHelper] at h,
      fun h => by simp [EpochMultiviewImplementation.nowCertificateHelper] at h⟩

theorem query_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EpochMultiviewAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) :
    let spec := AbstractEpochVote.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let vx :=
      ProofBuilder.treeOverNatVertex EpochMultiviewImplementation.pp spec
    let avx := AbstractEpochs.spec (Private := Private P) (Message := Message M)
      (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsQueryAt
      crypto codec (Invar pcall0) (vx.Qyp crypto codec pcall0)
        (avx.Qyp crypto codec (interpretPrivateCall pcall0))
      interpretExtra interpretNode EpochMultiviewImplementation.interface st
        id evt qy := by
  intro spec vx avx ⟨hinv, hq⟩
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  have h1 : InvarAt st := hinv
  have hq2 :
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
      st id evt qy := hq
  show AbstractEpochs.QueryValid ((interpretPrivateCall pcall0) codec) codec
    (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st)
      id evt
    (EpochMultiviewImplementation.interface codec evt qy)
  unfold AbstractEpochs.QueryValid
  rw [ifHonest_eq_ite_get!]
  split
  next hc =>
    have hal := semi_nodes_length codec st
    have hid : id < st.nodes.length := by rw [← hal]; exact hc.1
    have hs : st.nodes[id]!.isSome = true :=
        (semi_some_iff codec st id hid).1 hc.2
    have h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := ⟨hid, hs⟩
    have hnode :
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).nodes[id]!.get! = interpretNodeAt st.nodes[id]!.get! := by
      show (ProofBuilder.semiInterpretNodes interpretNode codec st)[id]!.get! =
          _
      rw [semi_nodes_get codec st id hid]; simp [hs]
    simp only [hnode]
    obtain ⟨hv1, hv2⟩ :=
        query_voted_at pcall0 cparams crypto codec st id evt qy h1 hq2 h3
    obtain ⟨hm1, hm2⟩ :=
        query_check_monotone pcall0 cparams crypto codec st id evt qy h1 hq2 h3
    refine ⟨hv1, hv2, fun cp e pf =>
        (query_checkAt pcall0 cparams crypto codec st id evt qy cp e
          pf h1 hq2 h3).1,
      fun e pf => query_merge_at pcall0 cparams crypto codec st id evt qy
        e pf h1 hq2 h3,
      hm1, hm2, query_amplifiesAuthentic pcall0 cparams crypto codec st id
        evt qy h1 hq2 h3,
      fun cp => by
        have h := query_nowVote_at pcall0 cparams crypto codec st id evt
            qy cp h1 hq2 h3
        revert h; cases evt <;> exact fun h => h,
      query_checkSecure pcall0 cparams crypto codec st id evt qy h1 hq2 h3,
      fun cp => query_nowCertificate_at pcall0 cparams crypto codec st id evt
        qy cp h1 hq2 h3⟩
  · trivial

noncomputable def instCtxAt {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query) (key : Nat) :
    EpochVoteAPI.Context :=
  match tr.base with
  | .local_ _ ctx _ =>
    match qy with
    | some q => EpochMultiviewImplementation.contextMap q ctx key
    | none =>
      ProofBuilder.overNatContext0
          (AbstractEpochVote.spec (Private := P) (Message := M)
          (Nonce := Nonce)) key
  | .global _ =>
    ProofBuilder.overNatContext0
        (AbstractEpochVote.spec (Private := P) (Message := M) (Nonce := Nonce))
        key

noncomputable def instBaseAt {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query) (key : Nat) :
    EnumeratedNetwork.Transition EpochVoteAPI.Context Nonce :=
  let kctx := instCtxAt pcall0 cparams crypto codec tr qy key
  match tr.base with
  | .local_ dest ctx l =>
    match l with
    | .timeout time => .local_ dest kctx (.timeout time)
    | .message _ _ msg _ =>
      match codec.dec msg with
      | some km =>
        if km.1 = key then .local_ dest kctx l else .global .noop
      | none => .global .noop
    | .interrupt =>
      if qy.isSome = true ∧ ctx.wake () = some key then
        .local_ dest kctx .interrupt
      else
        .global .noop
  | .global _ => .global .noop

def HonestDest {P Nonce : Type} (st : State P) (tr : Transition P Nonce) :
    Prop :=
  match tr.base with
  | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  | .global _ => False

def QueryMatchesDest {P Nonce : Type} (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) : Prop :=
  match tr.base with
  | .local_ _ _ _ => (qy.isSome = true ↔ HonestDest st tr)
  | .global _ => True

def KeyedMsg {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (key : Nat) : Prop :=
  match tr.base with
  | .local_ _ _ (.message _ _ msg _) =>
    match codec.dec msg with
    | some km => km.1 = key
    | none => False
  | _ => False

def WakeAt {P Nonce : Type} (tr : Transition P Nonce) (qy : Option Query)
    (key : Nat) : Prop :=
  qy.isSome = true ∧
  match tr.base with
  | .local_ _ ctx .interrupt => ctx.wake () = some key
  | _ => False

theorem setOf_singleton (k : Nat) : JoinProgram.setOf_ [k] = {k} := by
  simp [JoinProgram.setOf_, Dafny.Seq.set_]

theorem context_kctx {M : Type} (codec : Codec.Bytes (Nat × M))
    (evt : Event) (q : Query) (c : EpochMultiviewAPI.Context) :
    (EpochMultiviewImplementation.context codec evt q c).kctx =
      EpochMultiviewImplementation.contextMap q c := by
  unfold EpochMultiviewImplementation.context
  cases evt <;> try rfl
  simp only; split <;> rfl

theorem wrap_local {M Context NN AS AN : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : Context)
    (st : ProofBuilder.AbstractState (Nat → Option AS) (Nat → Option AN))
    (dest : Nat) (c : Context) (l : EnumeratedNetwork.LocalTransition NN) :
    ProofBuilder.wrapTransition crypto codec ctx0 st (.local_ dest c l) =
      .local_ dest (if dest < st.nodes.length ∧ st.nodes[dest]!.isSome =
          true then c else ctx0) l := by
  unfold ProofBuilder.wrapTransition
  simp only
  split
  next h1 =>
    rw [List.getElem!_eq_getElem _ _ h1]
    split <;> rename_i h2 <;> simp [h1, h2] <;> cases l <;> rfl
  · rename_i h1; simp [h1]; cases l <;> rfl

private theorem instTr_shape_none {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (key : Nat)
    (h : QueryMatchesDest st tr none) :
    match tr.base with
    | .local_ _ _ _ =>
      (instTr pcall0 cparams crypto codec st tr none key).base =
        instBaseAt pcall0 cparams crypto codec tr none key
    | .global _ => True := by
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    simp only [QueryMatchesDest, HonestDest] at h
    simp only [instTr, simRtr, JoinNetwork.transitionAt,
      ProofBuilder.restrictTransition, wrap_local, instBaseAt, instCtxAt]
    have hd : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) := by
      intro hc; simpa using h.2 hc
    simp only [hd, ↓reduceIte]
    cases l with
    | timeout t => rfl
    | message created src msg presigs =>
      simp only [JoinNetwork.baseTransitionAt]
      cases codec.dec msg <;> simp only <;> split_ifs <;>
        first | rfl | simp_all [ProofBuilder.treeOverNatContext0]
    | interrupt =>
      simp only [JoinNetwork.baseTransitionAt]
      split_ifs <;> first | rfl | simp_all [ProofBuilder.treeOverNatContext0]

private theorem instTr_shape_some {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (q : Query) (key : Nat)
    (h : QueryMatchesDest st tr (some q)) :
    match tr.base with
    | .local_ _ _ _ =>
      (instTr pcall0 cparams crypto codec st tr (some q) key).base =
        instBaseAt pcall0 cparams crypto codec tr (some q) key
    | .global _ => True := by
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    simp only [QueryMatchesDest, HonestDest] at h
    simp only [instTr, simRtr, JoinNetwork.transitionAt,
      ProofBuilder.restrictTransition, wrap_local, instBaseAt, instCtxAt]
    have hd := h.1 rfl
    simp only [hd, and_self, ↓reduceIte]
    cases l with
    | timeout t => simp [JoinNetwork.baseTransitionAt, context_kctx]
    | message created src msg presigs =>
      simp only [JoinNetwork.baseTransitionAt]
      cases codec.dec msg <;> simp only <;> split_ifs <;>
        first | rfl |
          simp_all
              [EpochMultiviewImplementation.context, EnumeratedNetwork.transitionEvent]
    | interrupt =>
      simp only [EnumeratedNetwork.transitionEvent]
      cases hw : ctx.wake () with
      | none =>
        rw [show EpochMultiviewImplementation.context codec .interrupt q ctx =
          { iter := [], kctx := EpochMultiviewImplementation.contextMap q ctx }
             from by simp [EpochMultiviewImplementation.context, hw]]
        simp only [JoinNetwork.baseTransitionAt]
        split_ifs <;> first | rfl | simp_all
      | some v =>
        rw [show EpochMultiviewImplementation.context codec .interrupt q ctx =
          { iter := [v], kctx := EpochMultiviewImplementation.contextMap q ctx }
             from by simp [EpochMultiviewImplementation.context, hw]]
        simp only [JoinNetwork.baseTransitionAt]
        split_ifs <;> first | rfl | simp_all [setOf_singleton]

theorem instTr_shape {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : Nat)
    (h : QueryMatchesDest st tr qy) :
    (instTr pcall0 cparams crypto codec st tr qy key).abs = tr.abs key ∧
    (match tr.base with
     | .global g => (instTr pcall0 cparams crypto codec st tr qy key).base =
         .global g
     | .local_ _ _ _ => True) ∧
    (match tr.base with
     | .local_ _ _ _ =>
       (instTr pcall0 cparams crypto codec st tr qy key).base =
         instBaseAt pcall0 cparams crypto codec tr qy key
     | .global _ => True) := by
  refine ⟨rfl, ?_, ?_⟩
  · rcases tr with ⟨base, abs⟩
    cases base with
    | global g => rfl
    | local_ _ _ _ => trivial
  · cases qy with
    | none => exact instTr_shape_none pcall0 cparams crypto codec st tr key h
    | some q => exact instTr_shape_some pcall0 cparams crypto
                 codec st tr q key h

noncomputable def instExtraNext {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : Nat)
    (h : Dafny.IMap.Mem st.extra key) : AbstractEpochVote.ExtraState P :=
  let trk := instTr pcall0 cparams crypto codec st tr qy key
  match trk.base with
  | .global .noop => Dafny.IMap.get st.extra key h
  | _ =>
    AbstractEpochVote.nextBase (pcall0 (JoinProgram.codecAt codec key)) crypto
        (JoinProgram.codecAt codec key) (instSt st key h) trk

def FrozenTick {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) : Prop :=
  (match tr.base with | .global .tick => True | _ => False) ∧
  ¬ (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp st

theorem i_map_get_congr {K V : Type} (m m' : K → Option V) (e : m = m') (k : K)
    (h : Dafny.IMap.Mem m k) (h' : Dafny.IMap.Mem m' k) :
    Dafny.IMap.get m k h = Dafny.IMap.get m' k h' := by
  subst e; rfl

theorem step_extra {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (∀ key, Dafny.IMap.Mem st'.extra key ↔ Dafny.IMap.Mem st.extra key) ∧
    (FrozenTick pcall0 cparams crypto codec st tr → st' = st) ∧
    ((match tr.base with | .global .noop => True | _ => False) → st' = st) ∧
    (¬ FrozenTick pcall0 cparams crypto codec st tr ∧
        ¬ (match tr.base with | .global .noop => True | _ => False) →
      ∀ key (h : Dafny.IMap.Mem st.extra key)
        (h' : Dafny.IMap.Mem st'.extra key), Dafny.IMap.get st'.extra key h' =
          instExtraNext pcall0 cparams crypto codec st tr qy key h) := by
  intro st'
  have hEmem : ∀ key, Dafny.IMap.Mem
      (((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
          codec pcall0) st
      (simRtr pcall0 cparams crypto codec st tr qy)) key ↔
      Dafny.IMap.Mem st.extra key := by
    intro key
    simp only [simVertex, ProofBuilder.treeOverNatVertex,
      ProofBuilder.treeOverNatVertexExtra, Dafny.IMap.Mem]
    by_cases hk : (st.extra key).isSome = true <;> simp [hk]
  have hEget : ∀ key h h', Dafny.IMap.get
        (((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
            codec pcall0) st
        (simRtr pcall0 cparams crypto codec st tr qy)) key h' =
        instExtraNext pcall0 cparams crypto codec st tr qy key h := by
    intro key h h'
    simp only [simVertex, ProofBuilder.treeOverNatVertex,
      ProofBuilder.treeOverNatVertexExtra, Dafny.IMap.get]
    simp only [h, ↓reduceDIte, Option.get_some]
    unfold ProofBuilder.treeOverNatVertexExtraKey instExtraNext instTr
    simp only [AbstractEpochVote.spec, instSt, ProofBuilder.treeOverNatContext0]
    split <;> split <;> first | rfl | simp_all
  have hshape : (FrozenTick pcall0 cparams crypto codec st tr → st' = st) ∧
      ((match tr.base with | .global .noop => True | _ => False) → st' = st) ∧
      (¬ FrozenTick pcall0 cparams crypto codec st tr ∧
          ¬ (match tr.base with | .global .noop => True | _ => False) →
        st'.extra =
          ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
              codec pcall0) st
          (simRtr pcall0 cparams crypto codec st tr qy)) := by
    rcases tr with ⟨base, abs⟩
    cases base with
    | global g =>
      cases g with
      | stabilize =>
        simp [st', simNext, ProofBuilder.next, simRtr,
          ProofBuilder.restrictTransition, FrozenTick]
      | tick =>
        by_cases ht :
          (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp st <;>
          simp [st', simNext, ProofBuilder.next, simRtr,
            ProofBuilder.restrictTransition, FrozenTick, ht]
      | noop =>
        simp [st', simNext, ProofBuilder.next, simRtr,
          ProofBuilder.restrictTransition, FrozenTick]
    | local_ dest ctx l =>
      simp [st', simNext, ProofBuilder.next, simRtr,
        ProofBuilder.restrictTransition, FrozenTick]
  obtain ⟨hf, hn, hx⟩ := hshape
  refine ⟨fun key => ?_, hf, hn, fun hc key h h' => ?_⟩
  · by_cases hc1 : FrozenTick pcall0 cparams crypto codec st tr
    · rw [hf hc1]
    · by_cases hc2 : (match tr.base with | .global .noop => True | _ => False)
      · rw [hn hc2]
      · rw [hx ⟨hc1, hc2⟩]; exact hEmem key
  · rw [i_map_get_congr _ _ (hx hc) key h' ((hEmem key).2 h)]
    exact hEget key h _

noncomputable def instNodeNext {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (n : AbstractEpochVote.Node) (key : Nat)
    (h : Dafny.IMap.Mem st.extra key) : AbstractEpochVote.Node :=
  let trk := instTr pcall0 cparams crypto codec st tr qy key
  match trk.base with
  | .global .noop => n
  | _ =>
    AbstractEpochVote.nextNode (pcall0 (JoinProgram.codecAt codec key)) crypto
      (JoinProgram.codecAt codec key) (instSt st key h) trk id n

theorem nextNodes_get {ES ET N C NN : Type} [Inhabited N]
    (nextNode : ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C NN ET → NodeID → N → N)
    (st : ProofBuilder.AbstractState ES N)
    (tr : AbstractNetwork.Transition C NN ET) (i : Nat)
    (h : i < st.nodes.length) : (ProofBuilder.nextNodes nextNode st tr)[i]! =
      (if st.nodes[i]!.isSome = true then some
                                           (nextNode st tr i st.nodes[i]!.get!)
       else none) := by
  rw [List.getElem!_eq_getElem _ _ (by simpa [ProofBuilder.nextNodes] using h),
      List.getElem!_eq_getElem _ _ h]
  simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  cases st.nodes[i] <;> simp

theorem step_nodes_shape {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    st'.stable = (st.stable ||
        (match tr.base with | .global .stabilize => true | _ => false)) ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ id : NodeID, id < st.nodes.length →
      st'.nodes[id]!.isSome = st.nodes[id]!.isSome) ∧
    ((match tr.base with | .global _ => True | .local_ _ _ _ => False) →
        st'.nodes = st.nodes) := by
  intro st'
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g =>
    cases g with
    | stabilize =>
      simp [st', simNext, ProofBuilder.next, simRtr,
          ProofBuilder.restrictTransition]
    | tick =>
      by_cases ht : (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp st <;>
        simp [st', simNext, ProofBuilder.next, simRtr,
            ProofBuilder.restrictTransition, ht]
    | noop =>
      simp [st', simNext, ProofBuilder.next, simRtr,
          ProofBuilder.restrictTransition]
  | local_ dest ctx l =>
    simp only [st', simNext, ProofBuilder.next, simRtr,
        ProofBuilder.restrictTransition]
    refine
        ⟨by simp, by simp [ProofBuilder.nextNodes], fun id hid => ?_,
                      fun h => by simp at h⟩
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    rw [nextNodes_get _ _ _ _ hid]
    split <;> simp_all

theorem nodeOf_next_h {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (id : NodeID)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    (simNext pcall0 cparams crypto codec st tr qy).nodes.length =
      st.nodes.length ∧
    (simNext pcall0 cparams crypto codec st tr qy).nodes[id]! = some
        (((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
        codec pcall0) st (simRtr pcall0 cparams crypto codec st tr qy) id
          st.nodes[id]!.get!) := by
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
    simp only [simNext, ProofBuilder.next]
    simp only [simRtr, ProofBuilder.restrictTransition,
      Bool.false_eq_true, false_and, ↓reduceIte]
    refine ⟨by simp [ProofBuilder.nextNodes], ?_⟩
    rw [nextNodes_get _ _ _ _ h2.1]
    simp [h2.2]

theorem node_key_eq {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (key : Nat) (h : Dafny.IMap.Mem st.extra key)
    (x : AbstractEpochVote.ExtraState P)
    (hx : x = Dafny.IMap.get st.extra key h) (n : AbstractEpochVote.Node) :
    ProofBuilder.treeOverNatVertexNodeKey
        (AbstractEpochVote.spec (Private := P) (Message := M) (Nonce := Nonce))
        crypto codec pcall0 st
        (simRtr pcall0 cparams crypto codec st tr qy) id x n key =
    instNodeNext pcall0 cparams crypto codec st tr qy id n key h := by
  subst hx
  unfold ProofBuilder.treeOverNatVertexNodeKey instNodeNext instTr
  simp only [AbstractEpochVote.spec, instSt, ProofBuilder.treeOverNatContext0]
  split <;> split <;> first | rfl | simp_all

theorem stepNode_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (key : Nat)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    st'.nodes[id]!.isSome = true ∧
    (Dafny.IMap.Mem st'.nodes[id]!.get! key ↔
      Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem st.nodes[id]!.get! key) ∧
    (∀ h : Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem st.nodes[id]!.get! key,
      (st'.nodes[id]!.get! key).get! =
        instNodeNext pcall0 cparams crypto codec st tr qy id
          (st.nodes[id]!.get! key).get! key h.1) := by
  intro st'
  obtain ⟨hl, hn⟩ := nodeOf_next_h pcall0 cparams crypto codec st tr qy id h1 h2
  have hnode :
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
      st
      (simRtr pcall0 cparams crypto codec st tr qy) id st.nodes[id]!.get! key =
      if h : Dafny.IMap.Mem st.extra key ∧
        Dafny.IMap.Mem st.nodes[id]!.get! key then
        some
          (ProofBuilder.treeOverNatVertexNodeKey
            (AbstractEpochVote.spec (Private := P) (Message := M)
            (Nonce := Nonce)) crypto codec pcall0 st
            (simRtr pcall0 cparams crypto codec st tr qy) id
          (Dafny.IMap.get st.extra key h.1)
            (Dafny.IMap.get st.nodes[id]!.get! key h.2) key)
      else none := rfl
  refine ⟨hl, by simp only [st']; rw [hn]; rfl, ?_, fun h => ?_⟩
  · simp only [st']; rw [hn, Option.get!_some]
    show Dafny.IMap.Mem
      (((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
          codec pcall0) st
      (simRtr pcall0 cparams crypto codec st tr qy) id st.nodes[id]!.get!) key ↔
        _
    unfold Dafny.IMap.Mem
    rw [hnode]
    by_cases hc : Dafny.IMap.Mem st.extra key ∧
        Dafny.IMap.Mem st.nodes[id]!.get! key
    · simp only [hc, and_self, ↓reduceDIte, Option.isSome_some, true_iff]; exact
          hc
    · simp only [hc, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true,
          false_iff]; exact hc
  · simp only [st']; rw [hn, Option.get!_some, hnode]
    simp only [h, and_self, ↓reduceDIte, Option.get!_some]
    rw [node_key_eq pcall0 cparams crypto codec st tr qy id key h.1 _ rfl]
    rw [Dafny.IMap.get_eq_get!]

theorem inst_next_params {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractEpochVote.State P)
    (trk : AbstractEpochVote.Transition P Nonce) :
    (AbstractEpochVote.nextBase (pcall0 codec) crypto codec stk trk).params =
      stk.extra.params ∧
    ((match trk.base with | .global _ => True | .local_ _ _ _ => False) →
      AbstractEpochVote.nextBase (pcall0 codec) crypto codec stk trk =
        stk.extra) ∧
    (match trk.base with
     | .local_ dest _ _ =>
       ¬ (dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome = true) →
         AbstractEpochVote.nextBase (pcall0 codec) crypto codec stk trk =
           stk.extra
     | .global _ => True) := by
  rcases stk with ⟨stable, delay, time, ⟨params, priv⟩, nodes⟩
  rcases trk with ⟨base, abs⟩
  cases base with
  | global g => cases g <;> simp [AbstractEpochVote.nextBase_old]
  | local_ dest ctx l =>
    by_cases hd : dest < nodes.length ∧ nodes[dest]!.isSome = true
    · simp only [AbstractEpochVote.nextBase_old, hd,
        AbstractEpochVote.nextExtra]
      refine ⟨rfl, fun h => h.elim, fun h => (h ⟨trivial, trivial⟩).elim⟩
    · simp [AbstractEpochVote.nextBase_old, hd]

theorem instBaseAt_shape {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query)
    (key : Nat) (dest : Nat) (ctx : EpochMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hl : tr.base = .local_ dest ctx l) :
    instBaseAt pcall0 cparams crypto codec tr qy key = .global .noop ∨
    ∃ c l', instBaseAt pcall0 cparams crypto codec tr qy key =
      .local_ dest c l' := by
  unfold instBaseAt
  rw [hl]
  cases l with
  | timeout t => exact Or.inr ⟨_, _, rfl⟩
  | message created src msg presigs =>
    simp only
    cases codec.dec msg with
    | none => exact Or.inl rfl
    | some km =>
      simp only
      split
      · exact Or.inr ⟨_, _, rfl⟩
      · exact Or.inl rfl
  | interrupt =>
    simp only
    split
    · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inl rfl

theorem inst_nodes_some_imp {P : Type} (st : State P) (key : Nat)
    (hk : Dafny.IMap.Mem st.extra key)
    (j : Nat) (hj : j < (instSt st key hk).nodes.length)
    (hs : (instSt st key hk).nodes[j]!.isSome = true) :
    j < st.nodes.length ∧ st.nodes[j]!.isSome = true := by
  have hl : (instSt st key hk).nodes.length = st.nodes.length := by
    simp [instSt, ProofBuilder.nodesOverNat]
  have hj' : j < st.nodes.length := by omega
  refine ⟨hj', ?_⟩
  have : (instSt st key hk).nodes[j]! =
      (ProofBuilder.nodesOverNat st.nodes key)[j]! := rfl
  rw [this, nodesOverNat_get _ _ _ hj'] at hs
  by_cases hc : st.nodes[j]!.isSome = true ∧
      Dafny.IMap.Mem st.nodes[j]!.get! key
  · exact hc.1
  · simp [hc] at hs

theorem inst_extra_shape {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : Nat)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      let x := Dafny.IMap.get st.extra key hk
      let x' := instExtraNext pcall0 cparams crypto codec st tr qy key hk
      x'.params = x.params ∧
      ((match tr.base with | .global _ => True | .local_ _ _ _ => False) →
          x' = x) ∧
      ((match tr.base with | .local_ _ _ _ => True | .global _ => False) ∧
        ¬ HonestDest st tr → x' = x) := by
  obtain ⟨hKS, hKN, _⟩ := h1
  refine ⟨hKS key, ?_⟩
  have hsh := instTr_shape pcall0 cparams crypto codec st tr qy key h2
  have hp := inst_next_params pcall0 crypto (JoinProgram.codecAt codec key)
    (instSt st key (hKS key)) (instTr pcall0 cparams crypto codec st tr qy key)
  intro x x'
  simp only [x', instExtraNext]
  split
  · exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  next hb =>
    refine ⟨hp.1, fun hg => hp.2.1 ?_, fun ⟨hl, hnd⟩ => ?_⟩
    · rcases htb : tr.base with g | ⟨dest, ctx, l⟩
      · have h21 := hsh.2.1
        rw [htb] at h21
        simp only at h21
        rw [h21]; trivial
      · rw [htb] at hg; exact hg.elim
    · rcases htb : tr.base with g | ⟨dest, ctx, l⟩
      · rw [htb] at hl; exact hl.elim
      · have hbase := hsh.2.2
        rw [htb] at hbase
        simp only at hbase
        rcases instBaseAt_shape pcall0 cparams crypto codec tr qy key dest ctx l
            htb with h | ⟨c, l', h⟩
        · exact (hb (hbase.trans h)).elim
        · have h4 := hp.2.2
          rw [hbase, h] at h4
          simp only [HonestDest, htb] at hnd
          exact h4 (fun hh => hnd
              (inst_nodes_some_imp st key (hKS key) dest hh.1 hh.2))

theorem vote_checkMonotonic_refl {P : Type}
    (pcall : AbstractEpochVote.PrivateCall P) (priv : P) :
    AbstractEpochVote.CheckMonotonic pcall priv priv :=
  ⟨fun _ _ h => h, fun _ _ => rfl⟩

theorem inst_priv_monotone {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : Nat)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      AbstractEpochVote.CheckMonotonic (pcall0 (JoinProgram.codecAt codec key))
        (Dafny.IMap.get st.extra key hk).priv
        (instExtraNext pcall0 cparams crypto codec st tr qy key hk).priv := by
  obtain ⟨hKS, _, _⟩ := h1
  refine ⟨hKS key, ?_⟩
  unfold instExtraNext
  dsimp only
  split
  · exact vote_checkMonotonic_refl _ _
  · generalize instTr pcall0 cparams crypto codec st tr qy key = trk
    rcases trk with ⟨base, abs⟩
    cases base with
    | global g =>
      cases g <;> simp [AbstractEpochVote.nextBase_old, instSt] <;>
        exact vote_checkMonotonic_refl _ _
    | local_ dest ctx l =>
      simp only [AbstractEpochVote.nextBase_old]
      split_ifs <;> first
        | exact vote_checkMonotonic_refl _ _
        | (simp only [AbstractEpochVote.nextExtra]
           split_ifs with hm
           · exact hm
           · exact vote_checkMonotonic_refl _ _)

theorem other_inst_node {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (n : AbstractEpochVote.Node) (key : Nat)
    (h1 : Dafny.IMap.Mem st.extra key) (h2 : QueryMatchesDest st tr qy)
    (h3 : match tr.base with | .local_ dest _ _ => id ≠
                              dest | .global _ => False) :
    instNodeNext pcall0 cparams crypto codec st tr qy id n key h1 = n := by
  unfold instNodeNext
  dsimp only
  split
  · rfl
  next hb =>
    have hsh := instTr_shape pcall0 cparams crypto codec st tr qy key h2
    revert hsh h3 hb
    rcases tr with ⟨base, abs⟩
    cases base with
    | global g => intro h3; exact h3.elim
    | local_ dest ctx l =>
      intro h3 hb hsh
      have hbase := hsh.2.2
      rcases instBaseAt_shape pcall0 cparams crypto codec
        ⟨.local_ dest ctx l, abs⟩ qy key dest ctx l rfl
        with h | ⟨c, l', h⟩
      · exact (hb (hbase.trans h)).elim
      · simp only [AbstractEpochVote.nextNode]
        rw [hbase, h]
        simp only at h3
        simp [h3]

theorem i_map_ext {V : Type} [Inhabited V] (m m' : Nat → Option V)
    (h : ∀ k, Dafny.IMap.Mem m k ∧ Dafny.IMap.Mem m' k ∧ (m k).get! =
        (m' k).get!) : m = m' := by
  funext k
  obtain ⟨h1, h2, h3⟩ := h k
  unfold Dafny.IMap.Mem at h1 h2
  cases hm : m k <;> cases hm' : m' k <;> simp_all

theorem opt_some_get {α : Type} [Inhabited α] (o : Option α)
    (h : o.isSome = true) : some o.get! = o := by
  cases o <;> simp_all

theorem step_nodes_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (st' : State P)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy)
    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : st' = simNext pcall0 cparams crypto codec st tr qy) :
    st'.nodes.length = st.nodes.length ∧
    (∀ id : NodeID, id < st.nodes.length →
      st'.nodes[id]!.isSome = st.nodes[id]!.isSome) ∧
    (∀ key : Nat, Dafny.IMap.Mem st.extra key) ∧
    (∀ (id : NodeID) (key : Nat), id < st.nodes.length ∧
      st.nodes[id]!.isSome = true → Dafny.IMap.Mem st.nodes[id]!.get! key) ∧
    (∀ (id : NodeID) (key : Nat), id < st.nodes.length ∧
      st.nodes[id]!.isSome = true → Dafny.IMap.Mem st'.nodes[id]!.get! key) ∧
    (∀ (id : NodeID) (key : Nat), id < st.nodes.length ∧
      st.nodes[id]!.isSome = true →
      ∀ hk : Dafny.IMap.Mem st.extra key, (st'.nodes[id]!.get! key).get! =
          instNodeNext pcall0 cparams crypto codec st tr qy id
            (st.nodes[id]!.get! key).get! key hk) ∧
    (match tr.base with
     | .local_ dest _ _ =>
       ∀ id : NodeID, id < st.nodes.length ∧
         st.nodes[id]!.isSome = true ∧ id ≠ dest →
         st'.nodes[id]! = st.nodes[id]!
     | .global _ => True) := by
  subst h4
  obtain ⟨hKS, hKN, _⟩ := h1
  have hsh := step_nodes_shape pcall0 cparams crypto codec st tr qy
  have hmem : ∀ (id : NodeID) (key : Nat), id < st.nodes.length ∧
      st.nodes[id]!.isSome = true →
      Dafny.IMap.Mem
        (simNext pcall0 cparams crypto codec st tr qy).nodes[id]!.get! key :=
    fun id key hid =>
      (stepNode_key pcall0 cparams crypto codec st tr qy id key h3 hid).2.2.1.2
          ⟨hKS key, hKN id key hid⟩
  have hget : ∀ (id : NodeID) (key : Nat), id < st.nodes.length ∧
      st.nodes[id]!.isSome = true → ∀ hk : Dafny.IMap.Mem st.extra key,
      ((simNext pcall0 cparams crypto codec st tr qy).nodes[id]!.get!
        key).get! = instNodeNext pcall0 cparams crypto codec st tr qy id
          (st.nodes[id]!.get! key).get! key hk :=
    fun id key hid hk =>
      (stepNode_key pcall0 cparams crypto codec st tr qy id key h3 hid).2.2.2
          ⟨hk, hKN id key hid⟩
  refine ⟨hsh.2.1, hsh.2.2.1, hKS, hKN, hmem, hget, ?_⟩
  revert h3 hmem hget
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · intro h3; exact h3.elim
  · intro h3 hmem hget id ⟨hid, hs, hne⟩
    have hs' := (stepNode_key pcall0 cparams crypto codec st tr qy id 0
      (by rw [htb]; trivial) ⟨hid, hs⟩).2.1
    rw [← opt_some_get _ hs', ← opt_some_get _ hs]
    congr 1
    apply i_map_ext
    intro k
    refine ⟨hmem id k ⟨hid, hs⟩, hKN id k ⟨hid, hs⟩, ?_⟩
    rw [hget id k ⟨hid, hs⟩ (hKS k)]
    apply other_inst_node
    · exact h2
    · rw [htb]; exact hne

theorem step_honestQuorum {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h : HonestQuorum st.nodes) :
    HonestQuorum (simNext pcall0 cparams crypto codec st tr qy).nodes := by
  obtain ⟨_, hl, hs, _⟩ := step_nodes_shape pcall0 cparams crypto codec st tr qy
  have : honestPart (simNext pcall0 cparams crypto codec st tr qy).nodes =
      honestPart st.nodes := by
    apply List.ext_getElem
    · simp [honestPart, hl]
    · intro i h1 h2
      have hi : i < st.nodes.length := by simpa [honestPart] using h2
      have hi' :
          i < (simNext pcall0 cparams crypto codec st tr qy).nodes.length := by
        omega
      have := hs i hi
      rw [List.getElem!_eq_getElem _ _ hi', List.getElem!_eq_getElem _ _ hi]
          at this
      simp only [honestPart, List.getElem_map]
      exact this
  unfold HonestQuorum at h ⊢
  rw [this, hl]; exact h

theorem step_invar {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy) :
    InvarAt (simNext pcall0 cparams crypto codec st tr qy) := by
  have hE := step_extra pcall0 cparams crypto codec st tr qy
  have hN := step_nodes_shape pcall0 cparams crypto codec st tr qy
  obtain ⟨hKS, hKN, hQ⟩ := h1
  refine ⟨fun e => (hE.1 e).2 (hKS e), ?_, step_honestQuorum pcall0 cparams
      crypto codec st tr qy hQ⟩
  intro id e ⟨hid, hs⟩
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · rw [hN.2.2.2 (by rw [htb]; trivial)] at hid hs ⊢
    exact hKN id e ⟨hid, hs⟩
  · have hl := step_nodes_local pcall0 cparams crypto codec st tr qy _
      ⟨hKS, hKN, hQ⟩ h2 (by rw [htb]; trivial) rfl
    have hid' : id < st.nodes.length := by rw [← hl.1]; exact hid
    have hs' : st.nodes[id]!.isSome = true := by rw [← hl.2.1 id hid']; exact hs
    exact hl.2.2.2.2.1 id e ⟨hid', hs'⟩

theorem ast_facts {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    ast.stable = st.stable ∧
    ast.extra = interpretExtraAt st ∧
    ast.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → ast.nodes[i]! =
        (if st.nodes[i]!.isSome = true then some
                                             (interpretNodeAt st.nodes[i]!.get!)
         else none)) :=
  ⟨rfl, rfl, semi_nodes_length codec st, fun i h => semi_nodes_get codec st i h⟩

theorem instTr_eq {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : Nat)
    (h : QueryMatchesDest st tr qy) (dest : Nat)
    (ctx : EpochMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hl : tr.base = .local_ dest ctx l) :
    instTr pcall0 cparams crypto codec st tr qy key =
      { base := instBaseAt pcall0 cparams crypto codec tr qy key, abs :=
          tr.abs key } := by
  have hsh := instTr_shape pcall0 cparams crypto codec st tr qy key h
  rw [hl] at hsh
  rcases hT : instTr pcall0 cparams crypto codec st tr qy key with ⟨b, a⟩
  rw [hT] at hsh
  simp only at hsh
  rw [hsh.1, hsh.2.2]

theorem local_node_next {M P Nonce : Type}
    (pcall0 : Codec.Bytes M → AbstractEpochVote.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractEpochVote.State P)
    (trk : AbstractEpochVote.Transition P Nonce)
    (dest : Nat) (c : EpochVoteAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : AbstractEpochVote.Node) (hb : trk.base = .local_ dest c l) :
    AbstractEpochVote.nextNode (pcall0 codec) crypto codec stk trk dest n =
      AbstractEpochVote.nextNodeLocal (pcall0 codec) crypto codec
        stk.nodes.length stk trk n := by
  simp only [AbstractEpochVote.nextNode, hb, ↓reduceIte]

theorem node_local_timeout {P Message Nonce : Type}
    (pcall : AbstractEpochVote.PrivateCall P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (size : Nat) (stk : AbstractEpochVote.State P)
    (trk : AbstractEpochVote.Transition P Nonce)
    (n : AbstractEpochVote.Node) (dest : Nat) (c : EpochVoteAPI.Context)
    (t : Time) (hb : trk.base = .local_ dest c (.timeout t)) :
    let n' := AbstractEpochVote.nextNodeLocal pcall crypto codec size stk trk n
    n'.voted = n.voted ∧ n'.votes = n.votes := by
  simp only [AbstractEpochVote.nextNodeLocal, hb]
  split_ifs <;> simp

theorem node_local_interrupt {P Message Nonce : Type}
    (pcall : AbstractEpochVote.PrivateCall P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (size : Nat) (stk : AbstractEpochVote.State P)
    (trk : AbstractEpochVote.Transition P Nonce)
    (n : AbstractEpochVote.Node) (dest : Nat) (c : EpochVoteAPI.Context)
    (pay : Runtime.Message) (hb : trk.base = .local_ dest c .interrupt)
    (hw : c.interrupt () = .wake pay) :
    let n' := AbstractEpochVote.nextNodeLocal pcall crypto codec size stk trk n
    n'.voted = (if n.voted.isNone = true then some pay else n.voted) ∧
      n'.votes = n.votes := by
  simp only [AbstractEpochVote.nextNodeLocal, hb,
      AbstractEpochVote.InterruptWakeOk, hw, true_and]
  split_ifs <;> simp

theorem node_local_message {P Message Nonce : Type}
    (pcall : AbstractEpochVote.PrivateCall P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (size : Nat) (stk : AbstractEpochVote.State P)
    (trk : AbstractEpochVote.Transition P Nonce)
    (n : AbstractEpochVote.Node) (dest : Nat) (c : EpochVoteAPI.Context)
    (created : Time) (src : NodeID) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce))
    (hb : trk.base = .local_ dest c (.message created src msg presigs)) :
    let n' := AbstractEpochVote.nextNodeLocal pcall crypto codec size stk trk n
    let v :=
      pcall.vote stk.extra.priv msg (EnumeratedNetwork.signMessages crypto presigs src)
    let counted := v.isSome = true ∧ v.get!.1 ∉ n.votes ∧
      c.checkPayload v.get!.2 () = true
    n'.votes = (if counted then n.votes.insert v.get!.1 v.get!.2 else n.votes) ∧
    n'.voted = (if n.voted.isNone = true ∧ counted ∧
        Quorum.superminority size (n.votes.size + 1) =
          true then some (c.payload ()) else n.voted) := by
  simp only [AbstractEpochVote.nextNodeLocal, hb, AbstractEpochVote.countedVote,
    EnumeratedNetwork.transitionEvent]
  generalize pcall.vote stk.extra.priv msg
      (EnumeratedNetwork.signMessages crypto presigs src) = v
  rcases v with _ | ⟨a, pay⟩
  · simp
  · by_cases ha : a ∈ n.votes
    · simp [ha]
    · by_cases hp : c.checkPayload pay () = true
      · simp only [Option.isSome_some, Option.get!_some, ha, not_false_eq_true,
          hp, and_self, ↓reduceIte, Dafny.Map.size_insert_of_not_mem _ _ _ ha]
        split_ifs <;> simp_all
      · simp [hp]

theorem dest_inst_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : Nat)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr) :
    match tr.base with
    | .local_ dest ctx _ =>
      ∃ hk : Dafny.IMap.Mem st.extra key,
        Dafny.IMap.Mem st.nodes[dest]!.get! key ∧
        (let n := (st.nodes[dest]!.get! key).get!
         let n' :=
           instNodeNext pcall0 cparams crypto codec st tr qy dest n key hk
         let x := Dafny.IMap.get st.extra key hk
         let evt := EnumeratedNetwork.transitionEvent crypto tr.base
         let pcall := pcall0 (JoinProgram.codecAt codec key)
         let cpk := EpochMultiviewImplementation.at_ ctx.checkPayload key
         n'.voted = (if n.voted.isNone = true ∧ (WakeAt tr qy key ∨
                 (KeyedMsg codec tr key ∧
                   (match evt with
                    | .message msg sigs =>
                        LeafAmplifies pcall x st.nodes.length n cpk msg sigs
                    | _ => False)))
            then some (ctx.summary key) else n.voted) ∧
         (n'.cert st.nodes.length = true ↔ n.cert st.nodes.length = true ∨
             (KeyedMsg codec tr key ∧
               (match evt with
                | .message msg sigs =>
                    LeafCertConds pcall x st.nodes.length n cpk msg sigs
                | _ => False))) ∧
         n'.votes =
           (if KeyedMsg codec tr key ∧
               (match evt with
                | .message msg sigs => LeafCounts pcall x n cpk msg sigs
                | _ => False)
            then
              (match evt with
               | .message msg sigs =>
                 let v := (pcall.vote x.priv msg sigs).get!
                 n.votes.insert v.1 v.2
               | _ => n.votes)
            else n.votes))
    | .global _ => True := by
  obtain ⟨hKS, hKN, hQ⟩ := h1
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · trivial
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    simp only [HonestDest, htb] at h3; exact h3
  have hq : qy.isSome = true := by
    simp only [QueryMatchesDest, HonestDest, htb] at h2; exact h2.2 hd
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 hq
  have htr :=
      instTr_eq pcall0 cparams crypto codec st tr (some q) key h2 dest ctx l htb
  have hk := hKS key
  have hm := hKN dest key hd
  have hlen : (instSt st key hk).nodes.length = st.nodes.length := by
    simp [instSt, ProofBuilder.nodesOverNat]
  refine ⟨hk, hm, ?_⟩
  intro n n' x evt pcall cpk
  let stk := instSt st key hk
  let trk : AbstractEpochVote.Transition P Nonce :=
    { base := instBaseAt pcall0 cparams crypto codec tr (some q) key,
        abs := tr.abs key }
  let nl :=
    AbstractEpochVote.nextNodeLocal pcall crypto (JoinProgram.codecAt codec key)
    stk.nodes.length stk trk n
  have hN : ∀ c l', instBaseAt pcall0 cparams crypto codec tr (some q) key =
      .local_ dest c l' → n' = nl := by
    intro c l' hb
    simp only [n', instNodeNext, htr]
    split
    · rename_i heq; rw [hb] at heq; cases heq
    · exact local_node_next pcall0 crypto (JoinProgram.codecAt codec key) stk
        trk dest c l' n hb
  have hG : instBaseAt pcall0 cparams crypto codec tr (some q) key =
      .global .noop → n' = n := by
    intro hb
    simp only [n', instNodeNext, htr]; rw [hb]
  have hevt : evt = EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l) := by simp only [evt]
  cases l with
  | timeout t =>
    have hb : instBaseAt pcall0 cparams crypto codec tr (some q) key =
        .local_ dest (EpochMultiviewImplementation.contextMap q ctx key)
          (.timeout t) := by
      simp only [instBaseAt, instCtxAt, htb]
    have hn' := hN _ _ hb
    obtain ⟨e1, e2⟩ :=
      node_local_timeout pcall crypto (JoinProgram.codecAt codec key)
      stk.nodes.length stk trk n dest _ t hb
    rw [hn']
    simp only [WakeAt, KeyedMsg, htb]
    simp only [and_false, or_self, false_and, ↓reduceIte, or_false]
    exact ⟨e1, by unfold AbstractEpochVote.Node.cert; rw [e2], e2⟩
  | message created src msg presigs =>
    have hevt' : evt =
        .message msg (EnumeratedNetwork.signMessages crypto presigs src) := by
      rw [hevt]; rfl
    have hpriv : stk.extra.priv = x.priv := rfl
    have hsl : stk.nodes.length = st.nodes.length := hlen
    have hcp :
        (EpochMultiviewImplementation.contextMap q ctx key).checkPayload =
        cpk := rfl
    have hpay : (EpochMultiviewImplementation.contextMap q ctx key).payload () =
        ctx.summary key := rfl
    cases hdec : codec.dec msg with
    | none =>
      have hb : instBaseAt pcall0 cparams crypto codec tr (some q) key =
          .global .noop := by simp only [instBaseAt, htb, hdec]
      have hn' := hG hb
      rw [hn']
      simp only [WakeAt, KeyedMsg, htb, hdec]
      simp
    | some km =>
      by_cases hkm : km.1 = key
      · have hb : instBaseAt pcall0 cparams crypto codec tr (some q) key =
            .local_ dest (EpochMultiviewImplementation.contextMap q ctx key)
              (.message created src msg presigs) := by
          simp only [instBaseAt, instCtxAt, htb, hdec, hkm, ↓reduceIte]
        have hn' := hN _ _ hb
        have E :=
          node_local_message pcall crypto (JoinProgram.codecAt codec key)
          stk.nodes.length stk trk n dest _ created src msg presigs hb
        obtain ⟨e1, e3⟩ : let V := pcall.vote x.priv msg
                               (EnumeratedNetwork.signMessages crypto presigs src)
            let C := V.isSome = true ∧ V.get!.1 ∉ n.votes ∧
                               cpk V.get!.2 () = true
            nl.votes =
              (if C then n.votes.insert V.get!.1 V.get!.2 else n.votes) ∧
            nl.voted = (if n.voted.isNone = true ∧ C ∧
              Quorum.superminority stk.nodes.length (n.votes.size + 1) = true
              then some (ctx.summary key) else n.voted) := E
        rw [hsl] at e3
        rw [hn', hevt']
        simp only [WakeAt, KeyedMsg, htb, hdec, hkm, LeafAmplifies,
            LeafCertConds, LeafCounts, AbstractEpochVote.Node.cert]
        rw [e1, e3]
        generalize pcall.vote x.priv msg
            (EnumeratedNetwork.signMessages crypto presigs src) = V
        by_cases hC : V.isSome = true ∧ V.get!.1 ∉ n.votes ∧
            cpk V.get!.2 () = true
        · simp only [hC, true_and, and_true, not_false_eq_true, ↓reduceIte,
            Dafny.Map.size_insert_of_not_mem _ _ _ hC.2.1]
          by_cases hc : Quorum.supermajority st.nodes.length n.votes.size = true
          · simp_all [Quorum.supermajority]; omega
          · simp [hc]
        · simp only [hC, false_and, and_false, ↓reduceIte, false_or]
          refine ⟨(ite_eq_right (by exact fun h => hC ⟨h.2.2.2.1, h.2.2.2.2.1,
              h.2.2.2.2.2.1⟩)).symm, ⟨Or.inl, fun h => h.elim id
            (fun h' => absurd ⟨h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1⟩ hC)⟩,
              trivial⟩
      · have hb : instBaseAt pcall0 cparams crypto codec tr (some q) key =
            .global .noop := by
          simp only [instBaseAt, htb, hdec, hkm, ↓reduceIte]
        have hn' := hG hb
        rw [hn']
        simp only [WakeAt, KeyedMsg, htb, hdec, hkm]
        simp
  | interrupt =>
    by_cases hw : ctx.wake () = some key
    · have hb : instBaseAt pcall0 cparams crypto codec tr (some q) key =
          .local_ dest (EpochMultiviewImplementation.contextMap q ctx key)
            .interrupt := by
        simp only [instBaseAt, instCtxAt, htb, hw, Option.isSome_some,
            and_self, ↓reduceIte]
      have hn' := hN _ _ hb
      have hint :
          (EpochMultiviewImplementation.contextMap q ctx key).interrupt () =
          .wake (ctx.summary key) := by
        simp [EpochMultiviewImplementation.contextMap,
              EpochMultiviewImplementation.interruptImpl, hw]
      obtain ⟨e1, e2⟩ : nl.voted = (if n.voted.isNone = true then some
                                                                       (ctx.summary key)
          else n.voted) ∧ nl.votes = n.votes :=
        node_local_interrupt pcall crypto (JoinProgram.codecAt codec key)
          stk.nodes.length stk trk n dest _ _ hb hint
      rw [hn', e1]; unfold AbstractEpochVote.Node.cert; rw [e2]
      simp only [WakeAt, KeyedMsg, htb, hw, Option.isSome_some, and_true,
        false_and, or_false, ↓reduceIte]
    · have hb : instBaseAt pcall0 cparams crypto codec tr (some q) key =
          .global .noop := by
        simp only [instBaseAt, htb, hw, and_false, ↓reduceIte]
      have hn' := hG hb
      rw [hn']
      simp only [WakeAt, KeyedMsg, htb, hw]
      simp

theorem amplifies_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (crypto : Cryptosystem Nonce) (h1 : InvarAt st) (h2 : HonestDest st tr)
    (h3 : match tr.base with
      | .local_ _ _ (.message _ _ msg _) => (codec.dec msg).isSome = true
      | _ => False) :
    match tr.base with
    | .local_ dest ctx (.message _ _ msg _) =>
      match codec.dec msg with
      | some km =>
        let k := km.1
        ∃ hk : Dafny.IMap.Mem st.extra k,
          Dafny.IMap.Mem st.nodes[dest]!.get! k ∧
          (let evt := EnumeratedNetwork.transitionEvent crypto tr.base
           let n := (st.nodes[dest]!.get! k).get!
           match evt with
           | .message emsg esigs =>
             amplifiesOf pcall0 codec (interpretPrivate st) ctx.checkPayload
               dest emsg esigs =
               (if LeafAmplifies (pcall0 (JoinProgram.codecAt codec k))
                   (Dafny.IMap.get st.extra k hk) st.nodes.length n
                     (EpochMultiviewImplementation.at_ ctx.checkPayload k) emsg
                     esigs
                then some k else none)
           | _ => True)
      | none => True
    | _ => True := by
  obtain ⟨hKS, hKN, _⟩ := h1
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · trivial
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    simp only [HonestDest, htb] at h2; exact h2
  cases l with
  | timeout t => trivial
  | interrupt => trivial
  | message created src msg presigs =>
    simp only
    cases hdec : codec.dec msg with
    | none => trivial
    | some km =>
      refine ⟨hKS km.1, hKN dest km.1 hd, ?_⟩
      simp only [EnumeratedNetwork.transitionEvent, amplifiesOf, interpretPrivate, hdec]
      by_cases hL : LeafAmplifies (pcall0 (JoinProgram.codecAt codec km.1))
          (Dafny.IMap.get st.extra km.1 (hKS km.1)) st.nodes.length
          (st.nodes[dest]!.get! km.1).get!
            (EpochMultiviewImplementation.at_ ctx.checkPayload km.1)
          msg (EnumeratedNetwork.signMessages crypto presigs src)
      · simp only [hL, ↓reduceIte]
        split
        · rfl
        · rename_i hn; exact
              (hn ⟨hKS km.1, hd.1, hd.2, hKN dest km.1 hd, trivial⟩).elim
      · simp only [hL, ↓reduceIte]
        split
        · rename_i hn; obtain ⟨_, _, _, _, h⟩ := hn; exact h.elim
        · rfl

theorem voted_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractEpochs.Transition (Private P) Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (h4 : atr.base = tr.base) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ _ =>
      let voted :=
        AbstractEpochs.nextVoted (interpretPrivateCall pcall0 codec) crypto
        codec (interpretPrivate st) (interpretNodeAt st.nodes[dest]!.get!) atr
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      ∀ key : Nat, Dafny.IMap.Mem st.nodes[dest]!.get! key ∧
          Dafny.IMap.Mem st'.nodes[dest]!.get! key ∧
        (key ∈ voted ↔ (st'.nodes[dest]!.get! key).get!.voted.isSome = true)
    | .global _ => True := by
  intro st'
  have hKS := h1.1
  have hKN := h1.2.1
  have hAmp := amplifies_at pcall0 codec st tr crypto h1 h3
  have hD := dest_inst_step pcall0 cparams crypto codec st tr qy
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · trivial
  have SL := step_nodes_local pcall0 cparams crypto codec st tr qy st' h1 h2
      (by rw [htb]; trivial) rfl
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    simp only [HonestDest, htb] at h3; exact h3
  have hq : qy.isSome = true := by
    simp only [QueryMatchesDest, HonestDest, htb] at h2; exact h2.2 hd
  refine ⟨SL.1, by rw [SL.2.1 dest hd.1]; exact hd.2, fun key =>
                    ⟨hKN dest key hd, SL.2.2.2.2.1 dest key hd, ?_⟩⟩
  rw [SL.2.2.2.2.2.1 dest key hd (hKS key)]
  have D := hD key h1 h2 h3
  rw [htb] at D
  obtain ⟨hk, hm, Dv, -, -⟩ := D
  rw [Dv]
  have hvo : ∀ e, e ∈ votedOf st.nodes[dest]!.get! ↔
      (st.nodes[dest]!.get! e).get!.voted.isSome = true := fun e =>
    ⟨fun h => h.2, fun h => ⟨hKN dest e hd, h⟩⟩
  have h4' : atr.base = .local_ dest ctx l := h4.trans htb
  rw [htb] at hAmp
  simp only [AbstractEpochs.nextVoted, h4', interpretNodeAt,
      AbstractEpochs.InterruptWakeOk]
  cases l with
  | timeout t =>
    simp only [WakeAt, KeyedMsg, htb, EnumeratedNetwork.transitionEvent]
    simp [hvo]
  | interrupt =>
    simp only [WakeAt, KeyedMsg, htb, hq, true_and, EnumeratedNetwork.transitionEvent,
        and_false, or_false]
    by_cases hw : ctx.wake () = some key
    · by_cases hv : (st.nodes[dest]!.get! key).get!.voted.isSome = true
      all_goals
        simp [hvo, hv, hw]
        split
        · rfl
        · rename_i hn; exact Option.isSome_iff_ne_none.2 hn
    · have hne : (ctx.wake ()).isSome = true → (ctx.wake ()).get! ≠ key := by
        intro hs he; apply hw; rw [← opt_some_get _ hs, he]
      simp only [hw, and_false, ↓reduceIte]
      split_ifs with hc
      · simp [hvo, Ne.symm (hne hc.1)]
      · exact hvo key
  | message created src msg presigs =>
    simp only [WakeAt, KeyedMsg, htb, EnumeratedNetwork.transitionEvent,
      false_or, ↓reduceIte, and_false]
    cases hdec : codec.dec msg with
    | none => simp [hvo]
    | some km =>
      have A := hAmp (by simp [hdec])
      simp only [hdec] at A
      obtain ⟨hk', hm', A⟩ := A
      simp only [EnumeratedNetwork.transitionEvent] at A
      simp only [interpretPrivateCall, privateAmplifies, A]
      by_cases hkk : km.1 = key
      · subst hkk
        by_cases hL : LeafAmplifies (pcall0 (JoinProgram.codecAt codec km.1))
            (Dafny.IMap.get st.extra km.1 hk) st.nodes.length
              (st.nodes[dest]!.get! km.1).get!
            (EpochMultiviewImplementation.at_ ctx.checkPayload km.1) msg
            (EnumeratedNetwork.signMessages crypto presigs src)
        · have hn := hL.1
          simp [hL, hn]
        · simp [hL, hvo]
      · by_cases hL : LeafAmplifies (pcall0 (JoinProgram.codecAt codec km.1))
            (Dafny.IMap.get st.extra km.1 hk') st.nodes.length
              (st.nodes[dest]!.get! km.1).get!
            (EpochMultiviewImplementation.at_ ctx.checkPayload km.1) msg
            (EnumeratedNetwork.signMessages crypto presigs src)
        · simp [hL, hvo, hkk, Ne.symm hkk]
        · simp [hL, hvo, hkk]

theorem qv_matches {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy) :
    QueryMatchesDest st tr qy := by
  unfold QueryMatchesDest HonestDest
  have h1 := h.1
  revert h1
  cases tr.base with
  | global g => intro _; trivial
  | local_ dest ctx l => intro h1; exact h1.symm

theorem hasCert_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (dest : Nat) (ctx : EpochMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (htb : tr.base = .local_ dest ctx l) (e : Nat) :
    HasCert (simNext pcall0 cparams crypto codec st tr qy).nodes e ↔
      HasCert st.nodes e ∨ (KeyedMsg codec tr e ∧
          (match EnumeratedNetwork.transitionEvent crypto tr.base with
           | .message msg sigs =>
             LeafCertConds (pcall0 (JoinProgram.codecAt codec e))
               (Dafny.IMap.get st.extra e (h1.1 e)) st.nodes.length
                 (st.nodes[dest]!.get! e).get!
               (EpochMultiviewImplementation.at_ ctx.checkPayload e) msg sigs
           | _ => False)) := by
  have hKS := h1.1
  have hKN := h1.2.1
  have SL := step_nodes_local pcall0 cparams crypto codec st tr qy _ h1 h2
      (by rw [htb]; trivial) rfl
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    simp only [HonestDest, htb] at h3; exact h3
  have D := dest_inst_step pcall0 cparams crypto codec st tr qy e h1 h2 h3
  rw [htb] at D
  obtain ⟨hk, hm, -, Dc, -⟩ := D
  have hoth := SL.2.2.2.2.2.2
  rw [htb] at hoth
  have hdc : ((simNext pcall0 cparams crypto codec st tr qy).nodes[dest]!.get!
      e).get!.cert st.nodes.length = true ↔
        (st.nodes[dest]!.get! e).get!.cert st.nodes.length = true ∨
        (KeyedMsg codec tr e ∧
          (match EnumeratedNetwork.transitionEvent crypto tr.base with
           | .message msg sigs =>
             LeafCertConds (pcall0 (JoinProgram.codecAt codec e))
               (Dafny.IMap.get st.extra e (h1.1 e)) st.nodes.length
                 (st.nodes[dest]!.get! e).get!
               (EpochMultiviewImplementation.at_ ctx.checkPayload e) msg sigs
           | _ => False)) := by
    rw [SL.2.2.2.2.2.1 dest e hd (hKS e)]
    rw [htb]
    exact Dc
  constructor
  · rintro ⟨id, hid, hs, hm', hc⟩
    rw [SL.1] at hc
    have hid' : id < st.nodes.length := by rw [← SL.1]; exact hid
    have hs' : st.nodes[id]!.isSome = true := by rw [← SL.2.1 id hid']; exact hs
    by_cases hdi : id = dest
    · subst hdi
      rcases hdc.1 hc with hc | hc
      · exact Or.inl ⟨id, hid', hs', hKN id e ⟨hid', hs'⟩, hc⟩
      · exact Or.inr hc
    · rw [hoth id ⟨hid', hs', hdi⟩] at hm' hc
      exact Or.inl ⟨id, hid', hs', hm', hc⟩
  · rintro (⟨id, hid, hs, hm', hc⟩ | hc)
    · have hid' :
          id < (simNext pcall0 cparams crypto codec st tr qy).nodes.length := by
        rw [SL.1]; exact hid
      have hs' := SL.2.1 id hid
      by_cases hdi : id = dest
      · subst hdi
        exact
            ⟨id, hid', by rw [hs']; exact hs, SL.2.2.2.2.1 id e ⟨hid, hs⟩,
                           by rw [SL.1]; exact hdc.2 (Or.inl hc)⟩
      · refine ⟨id, hid', by rw [hs']; exact hs, ?_⟩
        rw [hoth id ⟨hid, hs, hdi⟩, SL.1]
        exact ⟨hm', hc⟩
    · exact ⟨dest, by rw [SL.1]; exact hd.1, by rw
                                                 [SL.2.1 dest hd.1]; exact hd.2,
        SL.2.2.2.2.1 dest e hd, by rw [SL.1]; exact hdc.2 (Or.inr hc)⟩

theorem cert_at_shape {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (dest : Nat) (ctx : EpochMultiviewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
    (htb : tr.base = .local_ dest ctx l) :
    let c := AbstractEpochs.certificateAt (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) ctx.checkPayload dest
        (EnumeratedNetwork.transitionEvent crypto tr.base)
    let conds := fun e : Nat => KeyedMsg codec tr e ∧
      (match EnumeratedNetwork.transitionEvent crypto tr.base with
       | .message msg sigs =>
         LeafCertConds (pcall0 (JoinProgram.codecAt codec e))
           (Dafny.IMap.get st.extra e (h1.1 e)) st.nodes.length
             (st.nodes[dest]!.get! e).get!
           (EpochMultiviewImplementation.at_ ctx.checkPayload e) msg sigs
       | _ => False)
    (c.isSome = true → ∃ k, c.get!.1 = k + 1 ∧ conds k) ∧
    (∀ e, conds e → c.isSome = true ∧ c.get!.1 = e + 1) := by
  intro c conds
  have hKS := h1.1
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    simp only [HonestDest, htb] at h3; exact h3
  have hq : qy.isSome = true := by
    have := h2.1; rw [htb] at this; exact this.1 hd
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 hq
  have hv := h2.2 q rfl
  rw [htb] at hv
  simp only at hv
  cases l with
  | timeout t =>
    have hc : c = none := by
      simp [c, htb, EnumeratedNetwork.transitionEvent, AbstractEpochs.certificateAt]
    simp only [hc, conds, KeyedMsg, htb]
    simp
  | interrupt =>
    have hc : c = none := by
      simp [c, htb, EnumeratedNetwork.transitionEvent, AbstractEpochs.certificateAt]
    simp only [hc, conds, KeyedMsg, htb]
    simp
  | message created src msg presigs =>
    cases hdec : codec.dec msg with
    | none =>
      have hc : c = none := by
        simp [c, htb, EnumeratedNetwork.transitionEvent, AbstractEpochs.certificateAt,
          interpretPrivateCall, privateCertificate, certificateOf, hdec]
      simp only [hc, conds, KeyedMsg, htb, hdec]
      simp
    | some km =>
      obtain ⟨hk, hm, hlen, hnd, hQ⟩ :=
        inst_query pcall0 cparams crypto codec st dest
        (EnumeratedNetwork.transitionEvent crypto
            (.local_ dest ctx (.message created src msg presigs))) q km.1
        h1 hv hd
      have hev : JoinProgram.eventFor km.1 codec.dec
          (EnumeratedNetwork.transitionEvent crypto
              (.local_ dest ctx (.message created src msg presigs))) =
          .message msg (EnumeratedNetwork.signMessages crypto presigs src) := by
        simp [JoinProgram.eventFor, EnumeratedNetwork.transitionEvent, hdec]
      rw [hev] at hQ
      have hd' : dest < (instSt st km.1 hk).nodes.length ∧
          (instSt st km.1 hk).nodes[dest]!.isSome = true := by
        rw [hlen, hnd]; exact ⟨hd.1, rfl⟩
      have LC :=
        (leafCertificate_local pcall0 crypto (JoinProgram.codecAt codec km.1)
        (instSt st km.1 hk) dest _ (q.fn km.1) hd' hQ
        (EpochMultiviewImplementation.at_ ctx.checkPayload km.1)).2
      simp only [hlen, hnd, Option.get!_some] at LC
      have hc : c = (if (leafCertificate pcall0 (JoinProgram.codecAt codec km.1)
            (Dafny.IMap.get st.extra km.1 hk).priv
              (EpochMultiviewImplementation.at_ ctx.checkPayload km.1)
            dest msg (EnumeratedNetwork.signMessages crypto presigs src)).isSome = true
          then some (km.1 + 1,
                (leafCertificate pcall0 (JoinProgram.codecAt codec km.1)
            (Dafny.IMap.get st.extra km.1 hk).priv
                (EpochMultiviewImplementation.at_ ctx.checkPayload km.1)
            dest msg
              (EnumeratedNetwork.signMessages crypto presigs src)).get!) else none) := by
        simp only [c, htb, EnumeratedNetwork.transitionEvent,
            AbstractEpochs.certificateAt, interpretPrivateCall,
          privateCertificate, certificateOf, hdec, interpretPrivate]
        split
        · rfl
        · rename_i hn; exact (hn hk).elim
      simp only [instSt] at LC
      generalize hlc : leafCertificate pcall0 (JoinProgram.codecAt codec km.1)
            (Dafny.IMap.get st.extra km.1 hk).priv
              (EpochMultiviewImplementation.at_ ctx.checkPayload km.1)
            dest msg (EnumeratedNetwork.signMessages crypto presigs src) = lc at hc LC
      have hconds : ∀ e, conds e ↔ km.1 = e ∧ lc.isSome = true := by
        intro e
        simp only [conds, KeyedMsg, htb, hdec, EnumeratedNetwork.transitionEvent]
        constructor
        · rintro ⟨rfl, h⟩; exact ⟨rfl, LC.2 h⟩
        · rintro ⟨rfl, h⟩; exact ⟨rfl, LC.1 h⟩
      rw [hc]
      constructor
      · intro hs
        by_cases hL : lc.isSome = true
        · exact ⟨km.1, by simp [hL], (hconds _).2 ⟨rfl, hL⟩⟩
        · simp [hL] at hs
      · intro e he
        obtain ⟨rfl, hL⟩ := (hconds e).1 he
        simp [hL]

theorem certs_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match tr.base with
    | .local_ dest ctx _ =>
      let c := AbstractEpochs.certificateAt (interpretPrivateCall pcall0 codec)
        (interpretPrivate st) ctx.checkPayload dest evt
      certsOf st' =
          (if c.isSome = true then certsOf st ∪ {c.get!.1} else certsOf st)
    | .global _ => True := by
  intro st' evt
  have QM := qv_matches pcall0 cparams crypto codec st tr qy h2
  have hE := (step_extra pcall0 cparams crypto codec st tr qy).1
  have hKS := h1.1
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · trivial
  have CA :=
      cert_at_shape pcall0 cparams crypto codec st tr qy h1 h2 h3 dest ctx l htb
  have HC :=
      hasCert_step pcall0 cparams crypto codec st tr qy h1 QM h3 dest ctx l htb
  simp only at CA
  simp only [evt]
  generalize AbstractEpochs.certificateAt (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) ctx.checkPayload dest
      (EnumeratedNetwork.transitionEvent crypto tr.base) = c at CA ⊢
  obtain ⟨CA1, CA2⟩ := CA
  have hmem : ∀ x, x ∈ certsOf st' ↔ x = 0 ∨ ∃ e, HasCert st'.nodes e ∧
      e + 1 = x := by
    intro x
    simp only [certsOf, Set.mem_union, Set.mem_singleton_iff, Set.mem_image,
        Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨e, ⟨_, he⟩, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, he, hx⟩
    · rintro (h | ⟨e, he, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, ⟨(hE e).2 (hKS e), he⟩, hx⟩
  have hmem0 : ∀ x, x ∈ certsOf st ↔ x = 0 ∨ ∃ e, HasCert st.nodes e ∧
      e + 1 = x := by
    intro x
    simp only [certsOf, Set.mem_union, Set.mem_singleton_iff, Set.mem_image,
        Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨e, ⟨_, he⟩, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, he, hx⟩
    · rintro (h | ⟨e, he, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, ⟨hKS e, he⟩, hx⟩
  ext x
  rw [hmem]
  by_cases hcs : c.isSome = true
  · obtain ⟨k, hk1, hk2⟩ := CA1 hcs
    simp only [hcs, ↓reduceIte, Set.mem_union,
        Set.mem_singleton_iff, hmem0, hk1]
    constructor
    · rintro (h | ⟨e, he, hx⟩)
      · exact Or.inl (Or.inl h)
      · rcases (HC e).1 he with h | h
        · exact Or.inl (Or.inr ⟨e, h, hx⟩)
        · have := (CA2 e h).2; rw [hk1] at this
          right; omega
    · rintro ((h | ⟨e, he, hx⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨e, (HC e).2 (Or.inl he), hx⟩
      · exact Or.inr ⟨k, (HC k).2 (Or.inr hk2), h.symm⟩
  · simp only [hcs, ↓reduceIte, Bool.false_eq_true, hmem0]
    constructor
    · rintro (h | ⟨e, he, hx⟩)
      · exact Or.inl h
      · rcases (HC e).1 he with h | h
        · exact Or.inr ⟨e, h, hx⟩
        · exact (hcs (CA2 e h).1).elim
    · rintro (h | ⟨e, he, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, (HC e).2 (Or.inl he), hx⟩

theorem map_values_add {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : Dafny.Map K V) (k : K) (v : V) (h : k ∉ m) :
    (m.insert k v).values = m.values ∪ {v} := by
  ext x
  simp only [Finset.mem_union, Finset.mem_singleton, Dafny.Map.mem_values]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hjk : j = k
    · subst hjk; simp at hj; exact Or.inr hj.symm
    · rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hjk] at hj; exact Or.inl ⟨j, hj⟩
  · rintro (⟨j, hj⟩ | rfl)
    · have hjk : j ≠ k := by
        rintro rfl
        apply h
        rw [Dafny.Map.mem_iff_get?_isSome, hj]; rfl
      exact ⟨j, by rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hjk]; exact hj⟩
    · exact ⟨k, by simp⟩

theorem countedOf_mem (node : Node) (e : Nat) (pay : Runtime.Message) :
    (e, pay) ∈ countedOf node ↔
      Dafny.IMap.Mem node e ∧ pay ∈ (node e).get!.votes.values := by
  simp only [countedOf, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e', p', h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h
  · intro h; exact ⟨e, pay, h, rfl⟩

theorem counted_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractEpochs.Transition (Private P) Nonce) (qy : Option Query)
    (st' : State P) (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy)
    (h3 : HonestDest st tr) (h4 : atr.base = tr.base)
    (h5 : st' = simNext pcall0 cparams crypto codec st tr qy) :
    match tr.base with
    | .local_ dest _ _ =>
      (st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true) ∧
      countedOf st'.nodes[dest]!.get! =
        AbstractEpochs.nextCounted (interpretPrivateCall pcall0 codec) crypto
          (interpretPrivate st) (interpretNodeAt st.nodes[dest]!.get!) atr
    | .global _ => True := by
  have hKS := h1.1
  have hKN := h1.2.1
  have hD := dest_inst_step pcall0 cparams crypto codec st tr qy
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · trivial
  have SL := step_nodes_local pcall0 cparams crypto codec st tr qy st' h1 h2
      (by rw [htb]; trivial) h5
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    simp only [HonestDest, htb] at h3; exact h3
  refine ⟨⟨SL.1, by rw [SL.2.1 dest hd.1]; exact hd.2⟩, ?_⟩
  have h4' : atr.base = .local_ dest ctx l := h4.trans htb
  ext ⟨e, pay⟩
  rw [countedOf_mem]
  rw [SL.2.2.2.2.2.1 dest e hd (hKS e)]
  have D := hD e h1 h2 h3
  rw [htb] at D
  obtain ⟨hk, hm, -, -, Dv⟩ := D
  rw [Dv]
  simp only [AbstractEpochs.nextCounted, h4', interpretNodeAt]
  have hmem' := SL.2.2.2.2.1 dest e hd
  cases l with
  | timeout t =>
    simp only [KeyedMsg, htb, EnumeratedNetwork.transitionEvent, false_and,
        ↓reduceIte, countedOf_mem]
    simp [hmem', hm]
  | interrupt =>
    simp only [KeyedMsg, htb, EnumeratedNetwork.transitionEvent, false_and,
        ↓reduceIte, countedOf_mem]
    simp [hmem', hm]
  | message created src msg presigs =>
    simp only [KeyedMsg, htb, EnumeratedNetwork.transitionEvent]
    simp only [hmem', true_and]
    cases hdec : codec.dec msg with
    | none =>
      simp [interpretPrivateCall, privateCounts, countsOf, hdec,
          countedOf_mem, hm]
    | some km =>
      have hc : (interpretPrivateCall pcall0 codec).counts
          (interpretPrivate st) dest msg
          (EnumeratedNetwork.signMessages crypto presigs src) =
          (if ((pcall0 (JoinProgram.codecAt codec km.1)).vote
                (Dafny.IMap.get st.extra km.1 (hKS km.1)).priv
                msg (EnumeratedNetwork.signMessages crypto presigs src)).isSome = true ∧
              ((pcall0 (JoinProgram.codecAt codec km.1)).vote
                (Dafny.IMap.get st.extra km.1 (hKS km.1)).priv
                msg (EnumeratedNetwork.signMessages crypto presigs src)).get!.1 ∉
                (st.nodes[dest]!.get! km.1).get!.votes
            then some (km.1, ((pcall0 (JoinProgram.codecAt codec km.1)).vote
              (Dafny.IMap.get st.extra km.1 (hKS km.1)).priv msg
              (EnumeratedNetwork.signMessages crypto presigs src)).get!.2) else
                none) := by
        simp only [interpretPrivateCall, privateCounts, countsOf, hdec,
            interpretPrivate]
        split
        · rfl
        · rename_i hn; exact (hn ⟨hKS km.1, hd.1, hd.2, hKN dest km.1 hd⟩).elim
      rw [hc]
      simp only
      by_cases hke : km.1 = e
      · subst hke
        have hkk : hk = hKS km.1 := rfl
        subst hkk
        rcases hV : (pcall0 (JoinProgram.codecAt codec km.1)).vote
          (Dafny.IMap.get st.extra km.1 (hKS km.1)).priv msg
            (EnumeratedNetwork.signMessages crypto presigs src)
          with _ | ⟨a, pv⟩
        · simp [LeafCounts, countedOf_mem, hm, hV]
        · by_cases ha : a ∈ (st.nodes[dest]!.get! km.1).get!.votes
          · simp [LeafCounts, countedOf_mem, hm, ha, hV]
          · by_cases hp : ctx.checkPayload km.1 pv () = true
            · simp [LeafCounts, countedOf_mem, hm, ha, hp,
                EpochMultiviewImplementation.at_, map_values_add _ _ _ ha, hV]
            · simp [LeafCounts, countedOf_mem, hm, ha, hp,
                  EpochMultiviewImplementation.at_, hV]
      · have hke' : ¬ km.1 = e := hke
        simp only [hke', false_and, ↓reduceIte]
        by_cases hcv : ((pcall0 (JoinProgram.codecAt codec km.1)).vote
              (Dafny.IMap.get st.extra km.1 (hKS km.1)).priv
              msg (EnumeratedNetwork.signMessages crypto presigs src)).isSome = true ∧
            ((pcall0 (JoinProgram.codecAt codec km.1)).vote
              (Dafny.IMap.get st.extra km.1 (hKS km.1)).priv
              msg (EnumeratedNetwork.signMessages crypto presigs src)).get!.1 ∉
              (st.nodes[dest]!.get! km.1).get!.votes
        · rw [ite_eq_left hcv]
          simp only [Option.isSome_some, Option.get!_some, true_and]
          split_ifs
          · rw [Set.mem_union, Set.mem_singleton_iff, countedOf_mem]; simp
                [hm, Ne.symm hke]
          · rw [countedOf_mem]; simp [hm]
        · rw [ite_eq_right hcv]
          simp only [Option.isSome_none, Bool.false_eq_true,
              false_and, ↓reduceIte]
          rw [countedOf_mem]; simp [hm]

theorem priv_mono_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy) (k : Nat) :
    ∃ h' : Dafny.IMap.Mem (simNext pcall0 cparams crypto codec st tr qy).extra
      k, AbstractEpochVote.CheckMonotonic (pcall0 (JoinProgram.codecAt codec k))
        (Dafny.IMap.get st.extra k (h1.1 k)).priv
        (Dafny.IMap.get (simNext pcall0 cparams crypto codec st tr qy).extra
            k h').priv := by
  have hE := step_extra pcall0 cparams crypto codec st tr qy
  have h' := (hE.1 k).2 (h1.1 k)
  refine ⟨h', ?_⟩
  by_cases hc1 : FrozenTick pcall0 cparams crypto codec st tr
  · have := hE.2.1 hc1
    revert h'; rw [this]; intro h'; exact vote_checkMonotonic_refl _ _
  · by_cases hc2 : (match tr.base with | .global .noop => True | _ => False)
    · have := hE.2.2.1 hc2
      revert h'; rw [this]; intro h'; exact vote_checkMonotonic_refl _ _
    · rw [hE.2.2.2 ⟨hc1, hc2⟩ k (h1.1 k) h']
      obtain ⟨hk, hm⟩ :=
          inst_priv_monotone pcall0 cparams crypto codec st tr qy k h1 h2
      exact hm

theorem priv_monotone {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (st' : State P)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy)
    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : st' = simNext pcall0 cparams crypto codec st tr qy) :
    AbstractEpochs.CheckMonotonic (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) (interpretPrivate st') := by
  subst h4
  constructor
  · intro cp e pf hc
    simp only [interpretPrivateCall, PrivateCheck, CheckAt, interpretPrivate]
        at hc ⊢
    by_cases he : e = 0
    · simp only [he, ↓reduceIte] at hc ⊢; exact hc
    · simp only [he, ↓reduceIte] at hc ⊢
      obtain ⟨hk, hc⟩ := hc
      obtain ⟨h', hm⟩ :=
          priv_mono_key pcall0 cparams crypto codec st tr qy h1 h2 (e - 1)
      exact ⟨h', hm.1 _ _ hc⟩
  · intro e pf hr
    simp only [interpretPrivateCall, privateRecords, interpretPrivate] at hr ⊢
    by_cases he : e = 0
    · simp only [he, ↓reduceIte] at hr ⊢
    · simp only [he, ↓reduceIte] at hr ⊢
      obtain ⟨h', hm⟩ :=
          priv_mono_key pcall0 cparams crypto codec st tr qy h1 h2 (e - 1)
      rw [dite_eq_left (h1.1 (e - 1))] at hr ⊢
      rw [dite_eq_left h']
      exact hm.2 _ hr

theorem cast_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atr : AbstractEpochs.Transition (Private P) Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (h4 : atr.base = tr.base) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    castOf st' =
      AbstractEpochs.nextCast (interpretPrivateCall pcall0 codec) crypto codec
        ast atr := by
  intro st' ast
  have hKS := h1.1
  have AF := ast_facts codec st
  have VS := voted_step pcall0 cparams crypto codec st tr atr qy h1 h2 h3 h4
  have hD := dest_inst_step pcall0 cparams crypto codec st tr qy
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · simp only [HonestDest, htb] at h3
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    simp only [HonestDest, htb] at h3; exact h3
  have h4' : atr.base = .local_ dest ctx l := h4.trans htb
  rw [htb] at VS
  obtain ⟨-, -, VS⟩ := VS
  have hand :
      ast.nodes[dest]! = some (interpretNodeAt st.nodes[dest]!.get!) := by
    rw [AF.2.2.2 dest hd.1]; simp [hd.2]
  funext e
  have D := hD e h1 h2 h3
  rw [htb] at D
  obtain ⟨hk, hm, Dv, -, -⟩ := D
  have SL := step_nodes_local pcall0 cparams crypto codec st tr qy _ h1 h2
      (by rw [htb]; trivial) rfl
  have SO := SL.2.2.2.2.2.2
  rw [htb] at SO
  have hl' : dest < st'.nodes.length := by rw [SL.1]; exact hd.1
  have Cs : castOf st' e = (let n := (st.nodes[dest]!.get! e).get!
      let n' := instNodeNext pcall0 cparams crypto codec st tr qy dest n e hk
      if n.voted.isNone = true ∧ n'.voted.isSome = true then
        (castOf st e).insert dest n'.voted.get! else castOf st e) := by
    refine AbstractEpochVote.castOf_step _ _ dest _ _
      (by simp [ProofBuilder.nodesOverNat, st', SL.1])
      (by simpa [ProofBuilder.nodesOverNat] using hd.1) ?_ ?_ ?_ ?_
    · rw [nodesOverNat_get _ _ _ hd.1]; simp [hd.2, hm]
    · rw [nodesOverNat_get _ _ _ hl', SL.2.1 dest hd.1,
        ← SL.2.2.2.2.2.1 dest e hd (hKS e)]
      simp [hd.2]; exact ⟨SL.2.2.2.2.1 dest e hd, rfl⟩
    · intro k hk' hne
      have hk'' : k < st.nodes.length := by
        simpa [ProofBuilder.nodesOverNat] using hk'
      rw [nodesOverNat_get _ _ _ (by rw [SL.1]; exact hk''),
        nodesOverNat_get _ _ _ hk'', SL.2.1 k hk'']
      by_cases hs : st.nodes[k]!.isSome = true
      · rw [SO k ⟨hk'', hs, hne⟩]
      · simp [hs]
    · intro hv
      rw [Dv, ite_eq_right_iff.2 fun h => absurd hv (by
        rw [Option.isNone_iff_eq_none.1 h.1]; simp)]
  rw [Cs]
  have AE : ast.extra = interpretExtraAt st := AF.2.1
  have hH : HonestNode ast.nodes dest (interpretNodeAt st.nodes[dest]!.get!) :=
    honestNode_iff_getElem!.2 hand
  simp only [AbstractEpochs.nextCast, h4', ifHonest_of_honestNode hH, AE]
  simp only [interpretExtraAt]
  obtain ⟨-, -, VSe⟩ := VS e
  rw [SL.2.2.2.2.2.1 dest e hd (hKS e)] at VSe
  simp only [VSe]
  have hvo : e ∉ (interpretNodeAt st.nodes[dest]!.get!).voted ↔
      (st.nodes[dest]!.get! e).get!.voted.isNone = true := by
    simp only [interpretNodeAt, votedOf, Set.mem_ofPred_eq, hm, true_and]
    cases (st.nodes[dest]!.get! e).get!.voted <;> simp
  by_cases hc : (st.nodes[dest]!.get! e).get!.voted.isNone = true ∧
      (instNodeNext pcall0 cparams crypto codec st tr qy dest
        (st.nodes[dest]!.get! e).get! e hk).voted.isSome = true
  · have hc' : (instNodeNext pcall0 cparams crypto codec st tr qy dest
        (st.nodes[dest]!.get! e).get! e hk).voted.isSome = true ∧
          e ∉ (interpretNodeAt st.nodes[dest]!.get!).voted :=
      ⟨hc.2, hvo.2 hc.1⟩
    simp only [ite_eq_left hc, ite_eq_left hc']
    have hv := Dv
    split_ifs at hv with hcc
    · rw [hv]; rfl
    · rw [hv] at hc
      obtain ⟨hn1, hn2⟩ := hc
      rw [Option.isNone_iff_eq_none.1 hn1] at hn2
      exact absurd hn2 (by simp)
  · have hc' : ¬ ((instNodeNext pcall0 cparams crypto codec st tr qy dest
        (st.nodes[dest]!.get! e).get!
        e hk).voted.isSome = true ∧
          e ∉ (interpretNodeAt st.nodes[dest]!.get!).voted) :=
      fun h => hc ⟨hvo.1 h.2, h.1⟩
    simp only [ite_eq_right hc, ite_eq_right hc']

theorem interpretExtraAt_congr {P : Type} (st st' : State P)
    (he : st'.extra = st.extra)
    (hn : st'.nodes = st.nodes) : interpretExtraAt st' =
      interpretExtraAt st := by
  rcases st with ⟨s, d, t, x, n⟩
  rcases st' with ⟨s', d', t', x', n'⟩
  simp only at he hn
  subst he hn
  rfl

theorem i_map_ext_get {K V : Type} (m m' : K → Option V)
    (h1 : ∀ k, Dafny.IMap.Mem m k ↔ Dafny.IMap.Mem m' k)
    (h2 : ∀ k h h', Dafny.IMap.get m k h = Dafny.IMap.get m' k h') : m =
      m' := by
  funext k
  by_cases hk : Dafny.IMap.Mem m k
  · rw [Dafny.IMap.get_eq m k hk, Dafny.IMap.get_eq m' k ((h1 k).1 hk), h2]
  · have hk' : ¬ Dafny.IMap.Mem m' k := fun h => hk ((h1 k).2 h)
    unfold Dafny.IMap.Mem at hk hk'
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hk hk'
    rw [hk, hk']

theorem extra_kept {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy)
    (h3 : (match tr.base with | .global _ => True | .local_ _ _ _ => False) ∨
      ((match tr.base with | .local_ _ _ _ => True | .global _ => False) ∧
          ¬ HonestDest st tr)) :
    (simNext pcall0 cparams crypto codec st tr qy).extra = st.extra := by
  have hE := step_extra pcall0 cparams crypto codec st tr qy
  by_cases hc1 : FrozenTick pcall0 cparams crypto codec st tr
  · rw [hE.2.1 hc1]
  · by_cases hc2 : (match tr.base with | .global .noop => True | _ => False)
    · rw [hE.2.2.1 hc2]
    · apply i_map_ext_get _ _ hE.1
      intro k h h'
      rw [hE.2.2.2 ⟨hc1, hc2⟩ k h' h]
      obtain ⟨hk, -, hg, hb⟩ :=
          inst_extra_shape pcall0 cparams crypto codec st tr qy k h1 h2
      rcases h3 with h3 | h3
      · exact hg h3
      · exact hb h3

theorem transition_global {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st)
    (h2 : match tr.base with | .global _ => True | .local_ _ _ _ => False)
    (h3 : QueryMatchesDest st tr qy) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let apcall := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractEpochs.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    interpretExtraAt st' = AbstractEpochs.nextBase (apcall codec) crypto
      codec ast atr := by
  intro st' apcall ast atr
  have hx := extra_kept pcall0 cparams crypto codec st tr qy h1 h3 (Or.inl h2)
  have hn := (step_nodes_shape pcall0 cparams crypto codec st tr qy).2.2.2 h2
  rw [interpretExtraAt_congr st st' hx hn]
  have AE : ast.extra = interpretExtraAt st := rfl
  simp only [AbstractEpochs.nextBase_old, atr]
  revert h2
  rcases tr.base with g | ⟨dest, ctx, l⟩
  · intro _
    simp [AE, interpretExtraAt]
  · intro h2; exact h2.elim

theorem transition_byzantine {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st)
    (h2 : (match tr.base with | .local_ _ _ _ => True | .global _ => False) ∧
        ¬ HonestDest st tr)
    (h3 : QueryMatchesDest st tr qy) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let apcall := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractEpochs.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    interpretExtraAt st' = AbstractEpochs.nextBase (apcall codec) crypto
      codec ast atr := by
  intro st' apcall ast atr
  have hx := extra_kept pcall0 cparams crypto codec st tr qy h1 h3 (Or.inr h2)
  have SL :=
      step_nodes_local pcall0 cparams crypto codec st tr qy st' h1 h3 h2.1 rfl
  have AF := ast_facts codec st
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · have := h2.1; rw [htb] at this; exact this.elim
  have hoth := SL.2.2.2.2.2.2
  rw [htb] at hoth
  have hnd : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) := by
    have := h2.2; simp only [HonestDest, htb] at this; exact this
  have hn : st'.nodes = st.nodes := by
    apply List.ext_getElem SL.1
    intro i hi1 hi2
    rw [← List.getElem!_eq_getElem _ _ hi1, ← List.getElem!_eq_getElem _ _ hi2]
    by_cases hs : st.nodes[i]!.isSome = true
    · exact hoth i ⟨hi2, hs, fun h => hnd (h ▸ ⟨hi2, hs⟩)⟩
    · have hs' := SL.2.1 i hi2
      have e1 : st.nodes[i]! = none := by simpa using hs
      have e2 : st'.nodes[i]! = none := by rw [e1] at hs'; simpa using hs'
      rw [e1, e2]
  rw [interpretExtraAt_congr st st' hx hn]
  have AE : ast.extra = interpretExtraAt st := rfl
  have hand : ¬ (dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true) := by
    rintro ⟨h1', h2'⟩
    have hl : dest < st.nodes.length := by rw [← AF.2.2.1]; exact h1'
    rw [AF.2.2.2 dest hl] at h2'
    apply hnd ⟨hl, ?_⟩
    by_cases hs : st.nodes[dest]!.isSome = true
    · exact hs
    · simp [hs] at h2'
  simp only [AbstractEpochs.nextBase_old, atr, htb, hand, not_false_eq_true,
      ↓reduceIte, AE]

theorem transition_honest {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let apcall := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractEpochs.Transition (Private P) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    interpretExtraAt st' = AbstractEpochs.nextBase (apcall codec) crypto
      codec ast atr := by
  intro st' apcall ast atr
  have QM := qv_matches pcall0 cparams crypto codec st tr qy h2
  have AF := ast_facts codec st
  have CS := certs_step pcall0 cparams crypto codec st tr qy h1 h2 h3
  have CA := cast_step pcall0 cparams crypto codec st tr atr qy h1 QM h3 rfl
  have hE := step_extra pcall0 cparams crypto codec st tr qy
  have hKS := h1.1
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · simp only [HonestDest, htb] at h3
  have PM := priv_monotone pcall0 cparams crypto codec st tr qy st' h1 QM
      (by rw [htb]; trivial) rfl
  have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    simp only [HonestDest, htb] at h3; exact h3
  have hand : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true := by
    rw [AF.2.2.1, AF.2.2.2 dest hd.1, ite_eq_left hd.2]; exact ⟨hd.1, rfl⟩
  have AE : ast.extra = interpretExtraAt st := rfl
  have hnf : ¬ FrozenTick pcall0 cparams crypto codec st tr := by
    simp [FrozenTick, htb]
  have hnn : ¬ (match tr.base with | .global .noop => True | _ => False) := by
    simp [htb]
  have hpar : interpretParams st' = interpretParams st := by
    have h0 := (hE.1 0).2 (hKS 0)
    obtain ⟨hk, hp, -⟩ :=
        inst_extra_shape pcall0 cparams crypto codec st tr qy 0 h1 QM
    simp only [interpretParams, st', dite_eq_left h0, dite_eq_left (hKS 0)]
    rw [hE.2.2.2 ⟨hnf, hnn⟩ 0 (hKS 0) h0, hp]
  rw [htb] at CS
  simp only at CS
  simp only [AbstractEpochs.nextBase_old, atr, htb, hand, and_self,
    not_true_eq_false, ↓reduceIte, AbstractEpochs.nextExtra, AE,
    interpretExtraAt]
  have hp : (interpretTransition pcall0 cparams crypto codec st tr qy).priv =
      interpretPrivate st' := rfl
  rw [hp, ite_eq_left PM, hpar]
  have hcerts : AbstractEpochs.nextCerts (apcall codec) crypto ast
      { base := EnumeratedNetwork.Transition.local_ dest ctx l,
        abs := interpretTransition pcall0 cparams crypto codec st tr qy } =
          certsOf st' := by
    simp only [AbstractEpochs.nextCerts, AE, interpretExtraAt]
    rw [CS]
  have hcast : AbstractEpochs.nextCast (apcall codec) crypto codec ast
      { base := EnumeratedNetwork.Transition.local_ dest ctx l,
        abs := interpretTransition pcall0 cparams crypto codec st tr qy } =
          castOf st' := by
    have CA' : castOf st' =
        AbstractEpochs.nextCast (interpretPrivateCall pcall0 codec) crypto codec
        ast atr := CA
    rw [CA']
    simp only [atr, htb]
    rfl
  rw [hcerts, hcast]

theorem transition_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EpochMultiviewAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) :
    let spec := AbstractEpochVote.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx :=
      ProofBuilder.treeOverNatVertex EpochMultiviewImplementation.pp spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx.ctx0 EpochMultiviewImplementation.context (Invar pcall0)
      interpretExtra interpretNode (interpretTransition pcall0 cparams)
      (vx.extra' crypto codec pcall0)
        (AbstractEpochs.nextBase (interpretPrivateCall pcall0 codec) crypto
          codec) (vx.node' crypto codec pcall0)
      vx.Tickp (vx.Qyp crypto codec pcall0) AbstractEpochs.ContextStep
      st tr qy := by
  intro spec cparams vx ⟨hI, hQ, _⟩
  have hI' : InvarAt st := hI
  have hQ' : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy := hQ
  have QM := qv_matches pcall0 cparams crypto codec st tr qy hQ'
  show InvarAt (simNext pcall0 cparams crypto codec st tr qy) ∧
    interpretExtraAt (simNext pcall0 cparams crypto codec st tr qy) = _
  refine ⟨step_invar pcall0 cparams crypto codec st tr qy hI' QM, ?_⟩
  by_cases hg :
      (match tr.base with | .global _ => True | .local_ _ _ _ => False)
  · exact transition_global pcall0 cparams crypto codec st tr qy hI' hg QM
  · by_cases hh : HonestDest st tr
    · exact transition_honest pcall0 cparams crypto codec st tr qy hI' hQ' hh
    · have hl :
          match tr.base with | .local_ _ _ _ => True | .global _ => False := by
        revert hg; cases tr.base <;> simp
      exact transition_byzantine pcall0 cparams crypto codec st tr qy
          hI' ⟨hl, hh⟩ QM

theorem nodeOf_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (id : NodeID)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let vx := simVertex (M := M) (P := P) (Nonce := Nonce)
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    st'.nodes[id]! =
      some ((vx.node' crypto codec pcall0) st rtr id st.nodes[id]!.get!) :=
  nodeOf_next_h pcall0 cparams crypto codec st tr qy id h1 h2

theorem transition_node_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EpochMultiviewAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) (id : NodeID) :
    let spec := AbstractEpochVote.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx :=
      ProofBuilder.treeOverNatVertex EpochMultiviewImplementation.pp spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0 EpochMultiviewImplementation.context (Invar pcall0)
      interpretExtra interpretNode (interpretTransition pcall0 cparams)
      (vx.extra' crypto codec pcall0)
        (AbstractEpochs.nextBase (interpretPrivateCall pcall0 codec) crypto
          codec) (vx.node' crypto codec pcall0)
      (AbstractEpochs.nextNode (interpretPrivateCall pcall0 codec) crypto codec)
      vx.Tickp (vx.Qyp crypto codec pcall0) AbstractEpochs.ContextStep
      st tr qy id := by
  intro spec cparams vx ⟨hI, hQ, hid, hs, _⟩
  have hI' : InvarAt st := hI
  have hQ' : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy := hQ
  have QM := qv_matches pcall0 cparams crypto codec st tr qy hQ'
  have hn : st.nodes[id]!.get hs = st.nodes[id]!.get! := by
    rw [Option.get_eq_get!]
  simp only [hn]
  have NO := nodeOf_next_h pcall0 cparams crypto codec st tr qy id
  have hVS := voted_step pcall0 cparams crypto codec st tr
  have hCS := counted_step pcall0 cparams crypto codec st tr
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => rfl
  | local_ dest ctx l =>
  have htb : (⟨.local_ dest ctx l, abs⟩ : Transition P Nonce).base =
      .local_ dest ctx l := rfl
  have NO' := NO trivial ⟨hid, hs⟩
  have SL :=
      step_nodes_local pcall0 cparams crypto codec st _ qy _ hI' QM trivial rfl
  show interpretNode codec _ id ((vx.node' crypto codec pcall0) st
    (simRtr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) id
      st.nodes[id]!.get!) = _
  have hnode : (vx.node' crypto codec pcall0) st
      (simRtr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) id
      st.nodes[id]!.get! =
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy).nodes[id]!.get! := by
    rw [NO'.2]; rfl
  rw [hnode]
  simp only [AbstractEpochs.nextNode, interpretNode]
  by_cases hdi : id = dest
  · subst hdi
    simp only [↓reduceIte, AbstractEpochs.nextNodeLocal]
    have hh : HonestDest st ⟨.local_ id ctx l, abs⟩ := ⟨hid, hs⟩
    let atr : AbstractEpochs.Transition (Private P) Nonce :=
      { base := .local_ id ctx l,
        abs := interpretTransition pcall0 cparams crypto codec st
          ⟨.local_ id ctx l, abs⟩ qy }
    have V := hVS atr qy hI' QM hh rfl
    have C := hCS atr qy _ hI' QM hh rfl rfl
    obtain ⟨-, -, V⟩ := V
    obtain ⟨-, C⟩ := C
    have AP :
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).extra.priv = interpretPrivate st := rfl
    rw [AP, ← C]
    simp only [interpretNodeAt]
    congr 1
    ext key
    simp only [votedOf, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hv⟩ => (V key).2.2.2 hv, fun h =>
        ⟨(V key).2.1, (V key).2.2.1 h⟩⟩
  · simp only [hdi, ↓reduceIte]
    rw [SL.2.2.2.2.2.2 id ⟨hid, hs, hdi⟩]

theorem inst_fair_unfold {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : Nat)
    (task : AbstractEpochVote.Task) (h : Dafny.IMap.Mem st.extra key) :
    let vx := simVertex (M := M) (P := P) (Nonce := Nonce)
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let codeck := JoinProgram.codecAt codec key
    (ProofBuilder.Fair vx.Tickp (vx.Fair crypto codec pcall0)
        (ProofBuilder.AbstractTask.extraF (key, task)) st rtr ↔
      AbstractEpochVote.FairHelper (pcall0 codeck) crypto codeck task
        (instSt st key h)
        (instTr pcall0 cparams crypto codec st tr qy key)) := by
  intro vx rtr codeck
  constructor
  · intro hf; exact hf h
  · intro hf h'; exact hf

theorem certifyEnabled_at {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (e : Nat)
    (h1 : InvarAt st) (h2 : AbstractEpochs.CertifyEnabled
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) e) :
    ∃ he : Dafny.IMap.Mem st.extra e, AbstractEpochVote.CertifyEnabled
      (instSt st e he) := by
  obtain ⟨hk, hlen, hmem, hget⟩ := inst_nodes st e h1
  have AF := ast_facts codec st
  obtain ⟨hAV, hC, hS⟩ := h2
  refine ⟨hk, (AbstractEpochVote.certifyEnabled_iff _).2 ⟨?_, ?_, ?_⟩⟩
  · intro i ⟨hi, hs⟩
    obtain ⟨hi', hs'⟩ := inst_nodes_some_imp st e hk i hi hs
    rw [hget i hi', ite_eq_left hs', Option.get!_some]
    have hai : i <
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).nodes.length := by rw [AF.2.2.1]; exact hi'
    have := (AbstractEpochs.allVoted_iff _ _).1 hAV i
      ⟨hai, by rw [AF.2.2.2 i hi', ite_eq_left hs']; rfl⟩
    rw [AF.2.2.2 i hi', ite_eq_left hs', Option.get!_some] at this
    exact this.2
  · rintro ⟨i, hi, hs, hc⟩
    obtain ⟨hi', hs'⟩ := inst_nodes_some_imp st e hk i hi hs
    rw [hget i hi', ite_eq_left hs', Option.get!_some] at hc
    apply hC
    show e + 1 ∈ certsOf st
    rw [hlen] at hc
    exact Or.inr ⟨e, ⟨hk, i, hi', hs', hmem i ⟨hi', hs'⟩, hc⟩, rfl⟩
  · exact hS

theorem instBaseAt_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query)
    (key : Nat) (dest : Nat) (ctx : EpochMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hl : tr.base = .local_ dest ctx l)
    (d : Nat) (c : EpochVoteAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (hb : instBaseAt pcall0 cparams crypto codec tr qy key = .local_ d c l') :
    d = dest ∧ c = instCtxAt pcall0 cparams crypto codec tr qy key ∧ l' = l ∧
    (∀ cr src msg ps, l = .message cr src msg ps → KeyedMsg codec tr key) := by
  unfold instBaseAt at hb
  rw [hl] at hb
  cases l with
  | timeout t =>
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb
    obtain ⟨h1, h2, h3⟩ := hb
    exact ⟨h1.symm, h2.symm, h3.symm, fun _ _ _ _ h => by cases h⟩
  | interrupt =>
    simp only at hb
    split at hb
    · simp only [EnumeratedNetwork.Transition.local_.injEq] at hb
      obtain ⟨h1, h2, h3⟩ := hb
      exact ⟨h1.symm, h2.symm, h3.symm, fun _ _ _ _ h => by cases h⟩
    · cases hb
  | message cr src msg ps =>
    simp only at hb
    cases hdec : codec.dec msg with
    | none => rw [hdec] at hb; cases hb
    | some km =>
      rw [hdec] at hb
      simp only at hb
      split at hb
      next hkm =>
        simp only [EnumeratedNetwork.Transition.local_.injEq] at hb
        obtain ⟨h1, h2, h3⟩ := hb
        refine ⟨h1.symm, h2.symm, h3.symm, fun _ _ _ _ _ => ?_⟩
        simp only [KeyedMsg, hl, hdec]; exact hkm
      · cases hb

theorem vote_context_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : AbstractEpochs.ContextStep
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto codec
          st tr qy })
    (key : Nat) (hk : Dafny.IMap.Mem st.extra key) :
    AbstractEpochVote.ContextStep (instSt st key hk)
      (instTr pcall0 cparams crypto codec st tr qy key) := by
  have QM := qv_matches pcall0 cparams crypto codec st tr qy h2
  have AF := ast_facts codec st
  have hsh := instTr_shape pcall0 cparams crypto codec st tr qy key QM
  unfold AbstractEpochVote.ContextStep
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  ·
    have hg := hsh.2.1
    rw [htb] at hg
    rw [hg]; trivial
  have hbase := hsh.2.2
  rw [htb] at hbase
  simp only at hbase
  rcases instBaseAt_shape pcall0 cparams crypto codec tr qy key dest ctx l
      htb with hB | ⟨c, l', hB⟩
  · rw [hbase, hB]; trivial
  obtain ⟨-, hc, -, -⟩ :=
    instBaseAt_local pcall0 cparams crypto codec tr qy key dest ctx l htb dest
      c l' hB
  rw [hbase, hB]
  intro hdk
  obtain ⟨hd1, hd2⟩ := inst_nodes_some_imp st key hk dest
    (honestNode_iff_guard.1 hdk).1 (honestNode_iff_guard.1 hdk).2
  have hh : HonestDest st tr := by simp only [HonestDest, htb]; exact ⟨hd1, hd2⟩
  have hq : qy.isSome = true := by
    have := QM; simp only [QueryMatchesDest, htb] at this; exact this.2 hh
  obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.1 hq
  have hcq : c = EpochMultiviewImplementation.contextMap q ctx key := by
    rw [hc]; simp only [instCtxAt, htb, hq']
  have A := h3
  simp only [AbstractEpochs.ContextStep, htb] at A
  have hal : dest < (ProofBuilder.semiInterpretStateExtra codec
      interpretExtra interpretNode st).nodes.length := by
    rw [AF.2.2.1]; exact hd1
  have has : (ProofBuilder.semiInterpretStateExtra codec
      interpretExtra interpretNode st).nodes[dest]!.isSome = true := by
    rw [AF.2.2.2 dest hd1, ite_eq_left hd2]; rfl
  have A := A (honestNode_iff_guard.2 ⟨hal, has⟩) key
  intro id hid
  rw [hcq]
  exact A id hid

theorem fair_certify {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EpochMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (atask : AbstractEpochs.Task) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) (h1 : InvarAt st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : ProofBuilder.Fair (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Fair crypto codec pcall0)
      (ProofBuilder.AbstractTask.extraF
          (atask.epoch, AbstractEpochVote.Task.certifyF)) st
      (simRtr pcall0 cparams crypto codec st tr qy)) :
    AbstractEpochs.Fair ((interpretPrivateCall pcall0) codec) crypto codec atask
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto codec
          st tr qy } := by
  have hk := h1.1 atask.epoch
  have F := (AbstractEpochVote.fairHelper_old _ _ _ _ _ _).1
    ((inst_fair_unfold pcall0 cparams crypto codec st tr qy atask.epoch
      AbstractEpochVote.Task.certifyF hk).1 h3)
  have QM := qv_matches pcall0 cparams crypto codec st tr qy h2
  have AF := ast_facts codec st
  intro hCE
  obtain ⟨hk', hCEk⟩ := certifyEnabled_at codec st atask.epoch h1 hCE
  have F' := F hCEk
  have hsh := instTr_shape pcall0 cparams crypto codec st tr qy atask.epoch QM
  have hD :=
      dest_inst_step pcall0 cparams crypto codec st tr qy atask.epoch h1 QM
  have hCA := cert_at_shape pcall0 cparams crypto codec st tr qy h1 h2
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  ·
    have hg := hsh.2.1
    rw [htb] at hg
    rw [hg] at F'
    exact F'
  · have hbase := hsh.2.2
    rw [htb] at hbase
    simp only at hbase
    rcases instBaseAt_shape pcall0 cparams crypto codec tr qy atask.epoch
        dest ctx l htb with
      hB | ⟨c, l', hB⟩
    · rw [hbase, hB] at F'
      exact F'.elim
    obtain ⟨-, -, hl', -⟩ :=
      instBaseAt_local pcall0 cparams crypto codec tr qy atask.epoch dest ctx l
      htb dest c l' hB
    subst hl'
    obtain ⟨_, hilen, -, hget⟩ := inst_nodes st atask.epoch h1
    have hbt : (instTr pcall0 cparams crypto codec st tr qy atask.epoch).base =
        .local_ dest c l' := hbase.trans hB
    rw [hbt] at F'
    cases l' with
    | timeout t => exact F'.elim
    | interrupt => exact F'.elim
    | message cr src msg ps =>
      simp only at F'
      obtain ⟨hd1, hd2, hcert⟩ := F'
      obtain hh' := inst_nodes_some_imp st atask.epoch hk dest hd1 hd2
      have hh : HonestDest st tr := by simp only [HonestDest, htb]; exact hh'
      have hnd : (instSt st atask.epoch hk).nodes[dest]! =
          some (st.nodes[dest]!.get! atask.epoch).get! := by
        rw [hget dest hh'.1, ite_eq_left hh'.2]
      rw [hnd, Option.get!_some] at hcert
      have D := hD hh
      rw [htb] at D
      obtain ⟨hk3, hm3, -, Dc, -⟩ := D
      have hn' : instNodeNext pcall0 cparams crypto codec st tr qy dest
          (st.nodes[dest]!.get! atask.epoch).get! atask.epoch hk3 =
          AbstractEpochVote.nextNodeLocal
            (pcall0 (JoinProgram.codecAt codec atask.epoch)) crypto
            (JoinProgram.codecAt codec atask.epoch)
              (instSt st atask.epoch hk).nodes.length
            (instSt st atask.epoch hk)
              (instTr pcall0 cparams crypto codec st tr qy atask.epoch)
            (st.nodes[dest]!.get! atask.epoch).get! := by
        have LC :=
          local_node_next pcall0 crypto (JoinProgram.codecAt codec atask.epoch)
          (instSt st atask.epoch hk)
            (instTr pcall0 cparams crypto codec st tr qy atask.epoch) dest
          c _ (st.nodes[dest]!.get! atask.epoch).get! hbt
        unfold instNodeNext
        simp only
        split
        · rename_i heq; rw [hbt] at heq; cases heq
        · exact LC
      have hnc : ¬ (st.nodes[dest]!.get! atask.epoch).get!.cert
          st.nodes.length = true := by
        intro hc'
        apply ((AbstractEpochVote.certifyEnabled_iff _).1 hCEk).2.1
        exact ⟨dest, hd1, hd2, by rw [hnd, Option.get!_some, hilen]; exact hc'⟩
      have hconds := Dc.1 (by rw [hn', ← hilen]; exact hcert)
      rcases hconds with hc' | hconds
      · exact (hnc hc').elim
      obtain ⟨-, hCA2⟩ := hCA hh dest ctx _ htb
      have R := hCA2 atask.epoch (by
        show KeyedMsg codec tr atask.epoch ∧ _
        rw [htb]; exact hconds)
      rw [htb] at R
      exact ⟨honestNode_iff_guard.2 ⟨by rw [AF.2.2.1]; exact hh'.1,
        by rw [AF.2.2.2 dest hh'.1, ite_eq_left hh'.2]; rfl⟩, R⟩

theorem transition_task_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EpochMultiviewAPI.Parameters))
    (atask : AbstractEpochs.Task) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) :
    let spec := AbstractEpochVote.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx :=
      ProofBuilder.treeOverNatVertex EpochMultiviewImplementation.pp spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec vx.ctx0 EpochMultiviewImplementation.context
        (Invar pcall0) Orders.NatNat
      interpretExtra interpretNode (interpretTransition pcall0 cparams) measure_
      (vx.extra' crypto codec pcall0) (vx.node' crypto codec pcall0) vx.Tickp
        (vx.Qyp crypto codec pcall0)
      (vx.Fair crypto codec pcall0)
        (AbstractEpochs.Fair (interpretPrivateCall pcall0 codec) crypto codec)
      AbstractEpochs.ContextStep atask st tr qy := by
  intro spec cparams vx ⟨hI, hQ, _⟩
  have hI' : InvarAt st := hI
  have hQ' : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy := hQ
  have QM := qv_matches pcall0 cparams crypto codec st tr qy hQ'
  have SH := step_nodes_shape pcall0 cparams crypto codec st tr qy
  show AbstractEpochs.Fair ((interpretPrivateCall pcall0) codec)
      crypto codec atask
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy } ∨
    Orders.NatNat
      (measure_ codec atask (simNext pcall0 cparams crypto codec st tr qy)).1
      (measure_ codec atask st).1 ∨
    (¬ ProofBuilder.Fair vx.Tickp (vx.Fair crypto codec pcall0)
        (measure_ codec atask st).2 st
        (simRtr pcall0 cparams crypto codec st tr qy) ∧
      (measure_ codec atask st).1 =
        (measure_ codec atask
          (simNext pcall0 cparams crypto codec st tr qy)).1 ∧
      (measure_ codec atask st).2 =
        (measure_ codec atask (simNext pcall0 cparams crypto codec st tr qy)).2)
  have hst := SH.1
  by_cases hs : st.stable = true
  · have hs' :
        (simNext pcall0 cparams crypto codec st tr qy).stable = true := by
      rw [hst, hs]; rfl
    simp only [measure_, hs, hs', not_true_eq_false, ↓reduceIte, and_true]
    by_cases hF : ProofBuilder.Fair vx.Tickp (vx.Fair crypto codec pcall0)
        (ProofBuilder.AbstractTask.extraF
            (atask.epoch, AbstractEpochVote.Task.certifyF)) st
        (simRtr pcall0 cparams crypto codec st tr qy)
    · left
      exact fair_certify pcall0 cparams crypto codec atask st tr qy hI' hQ' hF
    · right; right; exact hF
  · by_cases hstab :
        (match tr.base with | .global .stabilize => True | _ => False)
    · have hs' :
          (simNext pcall0 cparams crypto codec st tr qy).stable = true := by
        rw [hst]; revert hstab; rcases
            tr.base with g | _ <;> [cases g; skip] <;> simp
      right; left
      simp only [measure_, hs, hs', Bool.false_eq_true,
        not_false_eq_true, ↓reduceIte, not_true_eq_false]
      show (0 : Nat) < 1 ∨ _
      exact Or.inl (by omega)
    · have hs' :
          (simNext pcall0 cparams crypto codec st tr qy).stable = false := by
        rw [hst]; revert hstab; rcases
            tr.base with g | _ <;> [cases g; skip] <;> simp_all
      right; right
      simp only [measure_, hs, hs', Bool.false_eq_true, not_false_eq_true,
          ↓reduceIte, and_true]
      simp only [ProofBuilder.Fair, simRtr, ProofBuilder.restrictTransition]
      revert hstab; rcases tr.base with g | _ <;> [cases g; skip] <;> simp

theorem traversal {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Nat × M))
    (aparams : List (Option EpochMultiviewAPI.Parameters))
    (hq : ProofBuilder.Params.HonestQuorum aparams) :
    Traverses pcall0 crypto codec aparams :=
  ⟨Orders.natNat_spec, side_query_relation,
    side_queryContextCompatible (P := P) (Nonce := Nonce) pcall0
      crypto codec aparams,
    side_queryEquivalencePreserved (P := P) (Nonce := Nonce) pcall0
      crypto codec aparams,
    side_contextEquivalencePreserved (P := P) (Nonce := Nonce) pcall0
      crypto codec aparams,
    side_queryValidCompatible (P := P) pcall0 crypto codec,
    fun st => state_condition_at pcall0 crypto codec aparams st hq,
    fun st id evt qy => query_condition_at pcall0 crypto codec
      aparams st id evt qy,
    fun st tr qy => transition_condition_at pcall0 crypto codec
      aparams st tr qy,
    fun st tr qy id => transition_node_condition_at pcall0 crypto codec
      aparams st tr qy id,
    fun atask st tr qy => transition_task_condition_at pcall0 crypto codec
      aparams atask st tr qy,
    fun st tr qy ⟨_, hqv, hcs⟩ key hk => vote_context_step pcall0
      (ProofBuilder.mapParams Function_.identity aparams) crypto codec st tr qy
      hqv hcs key hk⟩

theorem proof_ok {M P Nonce : Type} [DecidableEq M] :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params hq
  exact ⟨param_refinement params, traversal pcall crypto codec params hq⟩

theorem proof_from {M P Nonce : Type} [DecidableEq M] :
    ProofBuilderImplementation.EdgeFrom ProofBuilder.Params.UI
      (fun dir => ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir)
          EpochMultiviewImplementation.pp)
      (proof (M := M) (P := P) (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h => h.1.2, fun _ _ h =>
      EpochMultiviewImplementation.pp_ui h⟩

end EpochMultiviewRestriction
