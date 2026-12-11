import Framework.Link.Spec
import Lib4.SlotMultiview.Guards
import Lib4.Log.Guards
import Lib4.Pbft3.LogImplementation

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)

open Classical

namespace LogRestriction

abbrev ExtraState (P : Type) :=
  SeqNum → Option (AbstractSlotMultiview.ExtraState P)

abbrev Node := SeqNum → Option AbstractSlotMultiview.Node

abbrev State (P : Type) := ProofBuilder.AbstractState (ExtraState P) Node

abbrev ExtraTransition (P : Type) :=
  SeqNum → AbstractSlotMultiview.ExtraTransition P

abbrev Context :=
    JoinProgram.MapContext SeqNum SlotMultiviewAPI.Context

abbrev Transition (P Nonce : Type) :=
  AbstractNetwork.Transition LogAPI.Context Nonce (ExtraTransition P)

abbrev Query := ProgramBuilder.NatQuery SlotMultiviewAPI.Query

abbrev Task := SeqNum × AbstractSlotMultiview.Task

abbrev Message (M : Type) := SeqNum × M

abbrev sig (PC P M : Type) : ProofBuilder.Sig LogAPI.Parameters PC M :=
  .mk (ExtraState P) (ExtraTransition P) Node Context Query Task

abbrev Vertex (PC P M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P M) Nonce

abbrev PrePrivateCall (M P : Type) :=
    Codec.Bytes M → AbstractSlotMultiview.PrivateCall P

abbrev Private (P : Type) := ExtraState P

abbrev Edge (P M Nonce : Type) := ProofBuilder.AbstractEdge (ExtraState P)
  (AbstractLog.ExtraState (Private P))
  (ExtraTransition P)
  (AbstractLog.ExtraTransition (Private P))
  Node
  AbstractLog.Node
  M
  Query
  LogAPI.Context
  Nonce
  Task
  AbstractLog.Task
  (Nat × Nat)

def slotChecks (unseal_ : LogAPI.UnsealQ) (checkEpoch : LogAPI.CheckEpochQ)
    (merge : LogAPI.MergeQ) (num : SeqNum) : SlotMultiviewAPI.Checks :=
  LogImplementation.checks num unseal_ checkEpoch merge

def privateUnseal {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P)
    (unseal_ : LogAPI.UnsealQ) (checkEpoch : LogAPI.CheckEpochQ)
    (merge : LogAPI.MergeQ) (num : SeqNum) (epoch : Nat)
    (pf : ViewProof) : AbstractLog.Unsealed :=
  match priv num with
  | some e =>
    (pcall0 (JoinProgram.codecAt codec num)).unseal_ e.priv
      (slotChecks unseal_ checkEpoch merge num) epoch pf
  | none => none

noncomputable def slotCommit {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (unseal_ : LogAPI.UnsealQ)
    (checkEpoch : LogAPI.CheckEpochQ) (merge : LogAPI.MergeQ) (priv : Private P)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    Option (SeqNum × ViewValue) :=
  let ores := codec.dec msg
  match ores with
  | none => none
  | some v =>
    match priv v.1 with
    | none => none
    | some e =>
      let num := v.1
      let pcall := pcall0 (JoinProgram.codecAt codec num)
      let checks := slotChecks unseal_ checkEpoch merge num
      let res := pcall.commit checks e.priv id msg sigs
      if res.isSome = true ∧
          AbstractSlotMultiview.CheckViewProof pcall checks e.priv id
            (.message msg sigs) then
        some (num, res.get!)
      else
        none

noncomputable def privateCommit {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (unseal_ : LogAPI.UnsealQ)
    (checkEpoch : LogAPI.CheckEpochQ) (merge : LogAPI.MergeQ) (priv : Private P)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    Option (SeqNum × ViewValue) :=
  slotCommit pcall0 codec unseal_ checkEpoch merge priv id msg sigs

def privateSlotOf {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) : Option SeqNum :=
  let ores := codec.dec msg
  match ores with
  | some v => some v.1
  | none => none

def privateCertified {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P)
    (num : SeqNum) (epoch : Nat) : Option ViewValue :=
  match priv num with
  | some e => (pcall0 (JoinProgram.codecAt codec num)).certified e.priv epoch
  | none => none

def privateCertx {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P)
    (num : SeqNum) (e : Nat) (kind : Nat) (cert : ValueCertificate) :
    Option ViewValue :=
  match priv num with
  | some x => (pcall0 (JoinProgram.codecAt codec num)).certx x.priv e kind cert
  | none => none

def privateEntered {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (unseal_ : LogAPI.UnsealQ)
    (checkEpoch : LogAPI.CheckEpochQ) (merge : LogAPI.MergeQ) (priv : Private P)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    Option (SeqNum × Nat × ViewProof) :=
  let ores := codec.dec msg
  match ores with
  | none => none
  | some v =>
    match priv v.1 with
    | none => none
    | some e =>
      let num := v.1
      let r := (pcall0 (JoinProgram.codecAt codec num)).entered
        (slotChecks unseal_ checkEpoch merge num) e.priv id msg sigs
      match r with
      | some x => some (num, x.1, x.2)
      | none => none

noncomputable def interpretPrivateCall {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M)) :
    AbstractLog.PrivateCall (Private P) :=
  { unseal_ := privateUnseal pcall0 codec,
    commit := privateCommit pcall0 codec,
    slotx := privateSlotOf codec,
    certified := privateCertified pcall0 codec,
    certx := privateCertx pcall0 codec,
    entered := privateEntered pcall0 codec }

def interpretParams {P : Type} (extra : ExtraState P) :
    AbstractLog.Parameters :=
  match extra 0 with
  | some e => { leader0 := e.params.leader0 }
  | none => { leader0 := 0 }

def logOf {P : Type} (extra : ExtraState P) (num : SeqNum) : Option ViewValue :=
  match extra num with
  | some e => if e.decided.isSome = true then some e.decided.get! else none
  | none => none

def pfsOf {P : Type} (extra : ExtraState P) : Set (SeqNum × Nat × ViewProof ×
      ViewValue) :=
  {q | ∃ (num : SeqNum) (p : Nat × ViewProof × ViewValue),
    (match extra num with
     | some e => p ∈ e.pfs
     | none => False) ∧
    (num, p.1, p.2.1, p.2.2) = q}

def propsOf {P : Type} (extra : ExtraState P) :
    Set (SeqNum × Nat × ViewValue) :=
  {q
    | ∃ (num : SeqNum) (p : Nat × ViewValue),
    (match extra num with
     | some e => p ∈ e.props
     | none => False) ∧
    (num, p.1, p.2) = q}

def sentOf {P : Type} (extra : ExtraState P) (k : SeqNum × Nat) :
    Option ViewValue :=
  match extra k.1 with
  | some e => if (e.sent k.2).isSome =
      true then some (e.sent k.2).get! else none
  | none => none

def unstableOf {P : Type} (extra : ExtraState P) : Set (SeqNum × Nat) :=
  {k | match extra k.1 with
       | some e => k.2 ∈ e.unstable
       | none => False}

def deadlineAt {P : Type} (extra : ExtraState P)
    (k : SeqNum × Nat) : Option Time :=
  match extra k.1 with
  | some e =>
    if (e.deadlines k.2).isSome = true ∧ (e.sent k.2).isSome = true then
      some (e.deadlines k.2).get!
    else
      none
  | none => none

def deadlinesOf {P : Type} (extra : ExtraState P)
    (k : SeqNum × Nat) : Option Time :=
  if (deadlineAt extra k).isSome =
      true then some (deadlineAt extra k).get! else none

def valsOf {P : Type} (extra : ExtraState P) : Set ProtocolDefinitions.Value :=
  {v | ∃ num : SeqNum,
    match extra num with
    | some e => v ∈ e.vals
    | none => False}

theorem propVals_propsOf {P : Type} (extra : ExtraState P) :
    AbstractLog.propVals (propsOf extra) = valsOf extra := by
  ext v
  constructor
  · rintro ⟨num, e, n, ⟨e', v'⟩, hm, hq⟩
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl, rfl⟩ := hq
    exact ⟨n, by cases h : extra n <;> simp only [h] at hm ⊢; exact ⟨_, hm⟩⟩
  · rintro ⟨num, hm⟩
    cases h : extra num with
    | none => simp [h] at hm
    | some x =>
      simp only [h] at hm
      obtain ⟨e, he⟩ := hm
      exact ⟨num, e, num, (e, some v), by simp only [h]; exact he, rfl⟩

theorem mem_vals_of {P : Type} {st : State P} {v : ProtocolDefinitions.Value}
    (num : SeqNum) (h : match st.extra num with
      | some e => v ∈ e.vals
      | none => False) : v ∈ AbstractLog.propVals (propsOf st.extra) := by
  rw [propVals_propsOf]; exact ⟨num, h⟩

noncomputable def interpretExtraAt {P : Type} (st : State P) :
    AbstractLog.ExtraState (Private P) :=
  { params := interpretParams st.extra,
    priv := st.extra,
    log := logOf st.extra,
    pfs := pfsOf st.extra,
    sent := sentOf st.extra,
    unstable := unstableOf st.extra,
    deadlines := deadlinesOf st.extra,
    props := propsOf st.extra }

noncomputable def interpretExtra {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) : AbstractLog.ExtraState (Private P) :=
  interpretExtraAt st

def doneOf (node : Node) : Set SeqNum :=
  {num | Dafny.IMap.Mem node num ∧ (node num).get!.ccert.isSome = true}

def activeOf (node : Node) : Set SeqNum :=
  {num | Dafny.IMap.Mem node num ∧ (node num).get!.vproof.isSome = true}

def flagsOf (node : Node) : Set (SeqNum × Nat × ViewValue) :=
  {q
    | ∃ (num : SeqNum) (p : Nat × ViewValue),
    (Dafny.IMap.Mem node num ∧ p ∈ (node num).get!.flags) ∧ (num, p.1, p.2) = q}

def enteredOf (node : Node) : Set (SeqNum × Nat) :=
  {k | Dafny.IMap.Mem node k.1 ∧ k.2 ∈ (node k.1).get!.entered}

def retiredOf (node : Node) : Set SeqNum :=
  {num | Dafny.IMap.Mem node num ∧ (node num).get!.retired = true}

def interpretNodeAt (node : Node) : AbstractLog.Node :=
  { done := doneOf node, active := activeOf node, flags := flagsOf node,
    entered := enteredOf node, retired := retiredOf node }

def destRetired {P Nonce : Type} (st' : State P) (tr : Transition P Nonce) :
    Set SeqNum :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true then
      retiredOf st'.nodes[dest]!.get!
    else
      ∅
  | .global _ => ∅

def destNode {P Nonce : Type} (st' : State P) (tr : Transition P Nonce) :
    Option Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true then
      some st'.nodes[dest]!.get!
    else
      none
  | .global _ => none

def interpretNode {M P : Type} (codec : Codec.Bytes (Message M)) (st : State P)
    (id : NodeID) (node : Node) : AbstractLog.Node :=
  interpretNodeAt node

noncomputable def simVertex {M P Nonce : Type} :
    Vertex (PrePrivateCall M P) P (Message M) Nonce :=
  ProofBuilder.treeOverNatVertex LogImplementation.pp
    (AbstractSlotMultiview.spec (Private := P) (Message := M) (Nonce := Nonce))

noncomputable def simRtr {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
  let vx := simVertex (M := M) (P := P) (Nonce := Nonce)
  let brtr :=
    ProofBuilder.restrictTransition LogImplementation.context crypto codec
    vx.ctx0 qy tr.base
  { base := brtr, abs := tr.abs }

noncomputable def simNext {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) : State P :=
  let vx := simVertex (M := M) (P := P) (Nonce := Nonce)
  let rtr := simRtr pcall0 cparams crypto codec st tr qy
  ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
    (vx.node' crypto codec pcall0) st rtr

def slotSt {P : Type} (st : State P) (key : SeqNum)
    (h : Dafny.IMap.Mem st.extra key) : AbstractSlotMultiview.State P :=
  ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra key h,
    ProofBuilder.nodesOverNat st.nodes key⟩

noncomputable def slotTr {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) : AbstractSlotMultiview.Transition P Nonce :=
  let ctx0 := ProofBuilder.treeOverNatContext0
    (AbstractSlotMultiview.spec (Private := P) (Message := M) (Nonce := Nonce))
  let rtr := simRtr pcall0 cparams crypto codec st tr qy
  let rtr0 := ProofBuilder.wrapTransition crypto codec ctx0 st rtr.base
  JoinNetwork.transitionAt codec { base := rtr0, abs := rtr.abs } key

def iterOf (props : List LogAPI.Proposal) : List SeqNum :=
  let it := LogImplementation.slots props
  if it.length = (JoinProgram.setOf_ it).card then it else []

def ToMsg {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (key : SeqNum) : Prop :=
  match tr.base with
  | .local_ _ _ (.message _ _ msg _) =>
    match codec.dec msg with
    | some v => v.1 = key
    | none => False
  | _ => False

def startedWitness {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (st' : State P) (tr : Transition P Nonce) : Option SeqNum :=
  match tr.base with
  | .local_ dest _ (.message _ _ msg _) =>
    match codec.dec msg with
    | some v =>
      let num := v.1
      if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
          Dafny.IMap.Mem st'.nodes[dest]!.get! num ∧
          (st'.nodes[dest]!.get! num).get!.vproof.isSome = true then
        some num
      else
        none
    | none => none
  | _ => none

noncomputable def decisionWitness {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M))
    (st' : State P) (tr : Transition P Nonce) :
    Option (SeqNum × Nat × ViewValue) :=
  match tr.base with
  | .local_ _ _ (.message _ _ msg _) =>
    match codec.dec msg with
    | some v =>
      let num := v.1
      match st'.extra num with
      | some e =>
        if hw : e.decided.isSome = true ∧ ∃ w : Nat,
            (pcall0 (JoinProgram.codecAt codec num)).certified e.priv w =
              some e.decided.get! then
          some (num, Classical.choose hw.2, e.decided.get!)
        else
          none
      | none => none
    | none => none
  | _ => none

def flagsWitness {P Nonce : Type} (st' : State P) (tr : Transition P Nonce) :
    Set (SeqNum × Nat × ViewValue) :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true then
      flagsOf st'.nodes[dest]!.get!
    else
      ∅
  | .global _ => ∅

def enteredWitness {P Nonce : Type} (st' : State P) (tr : Transition P Nonce) :
    Set (SeqNum × Nat) :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true then
      enteredOf st'.nodes[dest]!.get!
    else
      ∅
  | .global _ => ∅

noncomputable def interpretTransition {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (cparams : List (Option LogAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    AbstractLog.ExtraTransition (Private P) :=
  let st' := simNext pcall0 cparams crypto codec st tr qy
  let e' := interpretExtraAt st'
  { priv := e'.priv,
    pfs := e'.pfs,
    flags := flagsWitness st' tr,
    started := startedWitness codec st' tr,
    decision := decisionWitness pcall0 codec st' tr,
    entered := enteredWitness st' tr,
    unstable := e'.unstable,
    deadlines := e'.deadlines,
    retired := destRetired st' tr,
    kdone :=
      (let d := destNode st' tr; if d.isSome = true then doneOf d.get! else ∅),
    kactive :=
      (let d := destNode st' tr; if d.isSome =
        true then activeOf d.get! else ∅),
    kentered :=
      (let d := destNode st' tr; if d.isSome =
        true then enteredOf d.get! else ∅),
    sent := e'.sent,
    props := e'.props }

def measure_ {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractLog.Task)
    (st : State P) : (Nat × Nat) × ProofBuilder.AbstractTask Task :=
  ((0, 0), .extraF (0, .idle))

def SlotsInState {P : Type} (extra : ExtraState P) : Prop :=
  ∀ num : SeqNum, Dafny.IMap.Mem extra num

def SlotsInNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (num : SeqNum), id < nodes.length ∧ nodes[id]!.isSome = true →
      Dafny.IMap.Mem nodes[id]!.get! num

def SlotParamsAgree {P : Type} (extra : ExtraState P) : Prop :=
  ∃ h : Dafny.IMap.Mem extra 0,
    ∀ num : SeqNum,
      match extra num with
      | some e => e.params = (Dafny.IMap.get extra 0 h).params
      | none => True

def InvarAt {P : Type} (st : State P) : Prop :=
  SlotsInState st.extra ∧
  SlotsInNodes st.nodes ∧
  SlotParamsAgree st.extra

def Invar {P Message Nonce : Type} (pcall0 : PrePrivateCall Message P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (SeqNum × Message))
    (st : State P) : Prop :=
  InvarAt st

noncomputable def refinement {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option LogAPI.Parameters))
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
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (SeqNum × M))
    (aparams : List (Option LogAPI.Parameters)) : Prop :=
  let spec := AbstractSlotMultiview.spec (Private := P) (Message := M)
    (Nonce := Nonce)
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall0 aparams crypto)
    LogImplementation.context
    LogImplementation.interface cparams aparams
    (ProofBuilder.treeOverNatVertex LogImplementation.pp spec) pcall0
    AbstractLog.spec (interpretPrivateCall pcall0)
    (ProofBuilder.treeOverNatContextStep spec AbstractSlotMultiview.contextStep)
    AbstractLog.contextStep

noncomputable def proof {M P Nonce : Type} :
    ProofBuilder.Edge Nonce (Nat × Nat) (sig (PrePrivateCall M P) P (Message M))
          (AbstractLog.sig (Codec.Bytes (SeqNum × M) →
          AbstractLog.PrivateCall (Private P)) (Private P) (Message M)) :=
  let spec := AbstractSlotMultiview.spec (Private := P) (Message := M)
    (Nonce := Nonce)

  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.Agree
              SlotMultiviewAPI.Parameters.toPublicParameters)
          LogImplementation.pp,
        vx := ProofBuilder.treeOverNatVertex LogImplementation.pp spec },
    aspec := AbstractLog.proofSpec,
    apcall := interpretPrivateCall,
    prog := LogImplementation.edge,
    cContextStep := ProofBuilder.treeOverNatContextStep spec
        AbstractSlotMultiview.contextStep,
    aContextStep := AbstractLog.contextStep }

end LogRestriction
