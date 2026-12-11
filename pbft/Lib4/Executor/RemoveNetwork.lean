import Lib4.Pbft3.ExecutorImplementation
import Framework.Link.AbstractProof
import Framework.Link.Reduction
import Framework.Link.Spec
import Lib4.Executor.Spec
import Framework.Linkaux.OkFrom

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace ExecutorRemoveNetwork

structure Private where

def interpretInit {Machine : Type}
    (params : List (Option (ExecutorAPI.Parameters Machine)))
    (init0 : Machine) : Machine :=
  if h : params.length = 0 then
    init0
  else
    match params[0]'(by omega) with
    | some v => v.init
    | none => interpretInit (params.drop 1) init0
termination_by params.length
decreasing_by simp only [List.length_drop]; omega

def interpretAllotment {Machine : Type}
    (params : List (Option (ExecutorAPI.Parameters Machine))) : SeqNum :=
  if h : params.length = 0 then
    0
  else
    match params[0]'(by omega) with
    | some v => v.allotment
    | none => interpretAllotment (params.drop 1)
termination_by params.length
decreasing_by simp only [List.length_drop]; omega

def interpretDir {Machine : Type}
    (params : List (Option (ExecutorAPI.Parameters Machine))) :
    Runtime.Directory.Indexed :=
  if h : params.length = 0 then
    default
  else
    match params[0]'(by omega) with
    | some v => v.dir
    | none => interpretDir (params.drop 1)
termination_by params.length
decreasing_by simp only [List.length_drop]; omega

def InitsAgree {Machine : Type}
    (params : List (Option (ExecutorAPI.Parameters Machine))) : Prop :=
  ∀ (i j : Nat) (p q : ExecutorAPI.Parameters Machine),
    HonestNode params i p → HonestNode params j q → p.init = q.init ∧
      p.allotment = q.allotment ∧ p.dir = q.dir

theorem getElem!_get_eq {α : Type} {l : List (Option α)} {i : Nat} {p : α}
    (hp : l[i]! = some p) (h : l[i]!.isSome = true) : l[i]!.get h = p := by
  simp [hp]

theorem getElem!_some_lt {α : Type} {l : List (Option α)} {i : Nat} {p : α}
    (hp : l[i]! = some p) : i < l.length := by
  by_contra hc
  rw [getElem!_neg l i hc] at hp
  cases hp

theorem interpretInit_cons {Machine : Type}
    (a : Option (ExecutorAPI.Parameters Machine))
    (l : List (Option (ExecutorAPI.Parameters Machine))) (init0 : Machine) :
    interpretInit (a :: l) init0 =
      match a with | some v => v.init | none => interpretInit l init0 := by
  rw [interpretInit]; rfl

theorem interpretAllotment_cons {Machine : Type}
    (a : Option (ExecutorAPI.Parameters Machine))
    (l : List (Option (ExecutorAPI.Parameters Machine))) :
    interpretAllotment (a :: l) =
      match a with | some v => v.allotment | none => interpretAllotment l := by
  rw [interpretAllotment]; rfl

theorem interpretDir_cons {Machine : Type}
    (a : Option (ExecutorAPI.Parameters Machine))
    (l : List (Option (ExecutorAPI.Parameters Machine))) :
    interpretDir (a :: l) =
      match a with | some v => v.dir | none => interpretDir l := by
  rw [interpretDir]; rfl

theorem interpretInit_agrees_some {Machine : Type}
    (params : List (Option (ExecutorAPI.Parameters Machine))) (init0 : Machine)
    (hag : ∀ (i j : Nat) (p q : ExecutorAPI.Parameters Machine),
      params[i]! = some p → params[j]! = some q → p.init = q.init ∧
        p.allotment = q.allotment ∧ p.dir = q.dir) :
    ∀ (id : Nat) (p : ExecutorAPI.Parameters Machine), params[id]! = some p →
        p.init = interpretInit params init0 ∧
          p.allotment = interpretAllotment params ∧
          p.dir = interpretDir params := by
  induction params with
  | nil => intro id p hp; simp at hp
  | cons a l ih =>
    intro id p hp
    rw [interpretInit_cons, interpretAllotment_cons, interpretDir_cons]
    cases a with
    | some v => exact hag id 0 p v hp (by simp)
    | none =>
      cases id with
      | zero => simp at hp
      | succ k =>
        simp only [List.getElem!_cons_succ] at hp
        apply ih _ k p hp
        intro i j p q hi hj
        exact hag (i+1) (j+1) p q
          (by simpa only [List.getElem!_cons_succ] using hi)
          (by simpa only [List.getElem!_cons_succ] using hj)

theorem interpretInit_agrees {Machine : Type}
    (params : List (Option (ExecutorAPI.Parameters Machine)))
    (init0 : Machine) (id : Nat) (h1 : InitsAgree params)
    (h2 : id < params.length ∧ params[id]!.isSome = true) :
    (params[id]!.get h2.2).init = interpretInit params init0 ∧
    (params[id]!.get h2.2).allotment = interpretAllotment params ∧
    (params[id]!.get h2.2).dir = interpretDir params := by
  apply interpretInit_agrees_some params init0 _ id _ (Option.some_get _).symm
  intro i j p q hi hj
  exact h1 i j p q (honestNode_iff_getElem!.2 hi) (honestNode_iff_getElem!.2 hj)

def ParamsFull {Machine : Type}
    (params : List (Option (ExecutorAPI.Parameters Machine))) : Prop :=
  ∀ (i j : Nat) (p q : ExecutorAPI.Parameters Machine),
    HonestNode params i p → HonestNode params j q →
    p.init = q.init ∧ p.allotment = q.allotment ∧ p.dir = q.dir ∧
      p.size = params.length ∧ p.id = i

theorem ParamsFull.of_agree {Machine : Type}
    {params : List (Option (ExecutorAPI.Parameters Machine))}
    (h : ProofBuilder.Params.Agree
      (fun p : ExecutorAPI.Parameters Machine => p.toPublicParameters) params)
    (hI : ExecutorImplementation.implParamsOk params) : ParamsFull params := by
  obtain ⟨pub, hpub⟩ := h
  intro i j p q hp hq
  have e1 := hpub i p hp
  have e2 := hpub j q hq
  have e : p.toPublicParameters = q.toPublicParameters := e1.trans e2.symm
  exact ⟨congrArg ExecutorAPI.PublicParameters.init e,
    congrArg ExecutorAPI.PublicParameters.allotment e,
    congrArg ExecutorAPI.PublicParameters.dir e,
    (hI i p hp).1, (hI i p hp).2⟩

theorem interpretInit_ok {Machine : Type}
    (params : List (Option (ExecutorAPI.Parameters Machine)))
    (init0 : Machine) (id : Nat) (h1 : ParamsFull params)
    (h2 : id < params.length ∧ params[id]!.isSome = true) :
    (params[id]!.get h2.2).init = interpretInit params init0 ∧
    (params[id]!.get h2.2).allotment = interpretAllotment params ∧
    (params[id]!.get h2.2).dir = interpretDir params ∧
    (params[id]!.get h2.2).size = params.length ∧
    (params[id]!.get h2.2).id = id := by
  have h := h1 id id _ _ (honestNode_of_guard h2) (honestNode_of_guard h2)
  have ha := interpretInit_agrees params init0 id
    (fun i j p q hp hq => ⟨(h1 i j p q hp hq).1, (h1 i j p q hp hq).2.1,
      (h1 i j p q hp hq).2.2.1⟩) h2
  exact ⟨ha.1, ha.2.1, ha.2.2, h.2.2.2⟩

def interpretExtraAt {Machine Result : Type} (init0 : Machine)
    (codec : Codec.Bytes ExecutorAPI.Message)
    (params : List (Option (ExecutorAPI.Parameters Machine)))
    (st : EnumeratedNetwork.State (ExecutorAPI.Node Machine Result)) :
    AbstractExecutor.ExtraState Private Machine :=
  { params :=
      { init := interpretInit params init0, allotment :=
         interpretAllotment params, dir := interpretDir params },
    priv := {} }

def interpretExtra {Machine Result : Type} (init0 : Machine)
    (codec : Codec.Bytes ExecutorAPI.Message)
    (params : List (Option (ExecutorAPI.Parameters Machine)))
    (st : EnumeratedNetwork.State (ExecutorAPI.Node Machine Result)) :
    AbstractExecutor.ExtraState Private Machine :=
  interpretExtraAt init0 codec params st

def abs {Machine Result : Type}
    (node : ExecutorAPI.Node Machine Result) :
    AbstractExecutor.Node Machine Result :=
  AbstractExecutor.abstract node

def interpretNode {Machine Result : Type}
    (codec : Codec.Bytes ExecutorAPI.Message)
    (params : List (Option (ExecutorAPI.Parameters Machine)))
    (st : EnumeratedNetwork.State (ExecutorAPI.Node Machine Result))
    (id : NodeID) (node : ExecutorAPI.Node Machine Result) :
    AbstractExecutor.Node Machine Result :=
  abs node

def interpretTransition {Machine Result Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ExecutorAPI.Message)
    (params : List (Option (ExecutorAPI.Parameters Machine)))
    (st : EnumeratedNetwork.State (ExecutorAPI.Node Machine Result))
    (tr : EnumeratedNetwork.Transition ExecutorAPI.Context Nonce) :
    AbstractExecutor.ExtraTransition Private :=
  { priv := {} }

def measure_ {Machine Result Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ExecutorAPI.Message)
    (params : List (Option (ExecutorAPI.Parameters Machine)))
    (task : AbstractExecutor.Task)
    (st : EnumeratedNetwork.State (ExecutorAPI.Node Machine Result)) :
    Nat × EnumeratedNetwork.Task :=
  (0, EnumeratedNetwork.Task.stabilizeF)

def Invar {Machine Result : Type}
    (codec : Codec.Bytes ExecutorAPI.Message)
    (params : List (Option (ExecutorAPI.Parameters Machine)))
    (st : EnumeratedNetwork.State (ExecutorAPI.Node Machine Result)) : Prop :=
  st.nodes.length = params.length ∧
  (∀ i : Nat, ∀ h : i < st.nodes.length ∧ st.nodes[i]!.isSome = true,
    params[i]! = some (st.nodes[i]!.get h.2).params)

theorem invar_params {Machine Result : Type}
    (codec : Codec.Bytes ExecutorAPI.Message)
    (params : List (Option (ExecutorAPI.Parameters Machine)))
    (st : EnumeratedNetwork.State (ExecutorAPI.Node Machine Result)) (id : Nat)
    (h1 : ParamsFull params) (h2 : Invar codec params st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    (st.nodes[id]!.get h3.2).params.size = st.nodes.length ∧
    (st.nodes[id]!.get h3.2).params.id = id ∧
    (st.nodes[id]!.get h3.2).params.allotment = interpretAllotment params ∧
    (st.nodes[id]!.get h3.2).params.dir = interpretDir params := by
  have hp := h2.2 id h3
  have hl : id < params.length := h2.1 ▸ h3.1
  have hs : params[id]!.isSome = true := by simp [hp]
  have h := interpretInit_ok params (st.nodes[id]!.get h3.2).params.init id h1
      ⟨hl, hs⟩
  rw [getElem!_get_eq hp] at h
  exact ⟨h.2.2.2.1.trans h2.1.symm, h.2.2.2.2, h.2.1, h.2.2.1⟩

theorem installing_params {Machine Result : Type} (mcodec : Codec.Bytes Machine)
    (rcodec : Codec.Bytes Result)
    (n : ExecutorAPI.Node Machine Result)
    (install : ExecutorAPI.Install) :
    (ExecutorAPI.installing mcodec rcodec n install).params =
      n.params := by
  unfold ExecutorAPI.installing
  rcases install with _ | ⟨h, cnts, snap⟩
  · rfl
  · simp only
    split
    · split <;> rfl
    · rfl

theorem installing_with_params {Machine Result : Type}
    (mcodec : Codec.Bytes Machine) (rcodec : Codec.Bytes Result)
    (n : ExecutorAPI.Node Machine Result)
    (p : ExecutorAPI.Parameters Machine) (hid : p.id = n.params.id)
    (install : ExecutorAPI.Install) :
    ExecutorAPI.installing mcodec rcodec
      { n with params := p } install =
      { ExecutorAPI.installing mcodec rcodec n
          install with params := p } := by
  unfold ExecutorAPI.installing
  rcases install with _ | ⟨h, cnts, snap⟩
  · rfl
  · simp only
    split
    · split <;> rfl
    · rfl

theorem concrete_agrees (A : ReplicationServiceAPI.App)
    (node : ExecutorAPI.Node A.Machine A.Result) (size : NodeID) :
    let cnode := AbstractExecutor.concrete node.params.dir size node.params.id
      node.params.allotment (abs node)
    (∀ install : ExecutorAPI.Install, ∀ cmds : List ExecutorAPI.Command,
      abs (ExecutorAPI.next A node cmds install) =
        abs (ExecutorAPI.next A cnode cmds install)) ∧
    (size = node.params.size →
      (∀ install : ExecutorAPI.Install, ∀ cmds : List ExecutorAPI.Command,
        ExecutorAPI.snapshotAfter A node install cmds =
          ExecutorAPI.snapshotAfter A cnode install cmds) ∧
      (∀ install : ExecutorAPI.Install, ∀ cmds : List ExecutorAPI.Command,
        ExecutorAPI.allResults A node install cmds =
          ExecutorAPI.allResults A cnode install cmds)) := by
  intro cnode
  have hc : cnode = { node with params := cnode.params } := rfl
  have hid : cnode.params.id = node.params.id := rfl
  have hal : cnode.params.allotment = node.params.allotment := rfl
  have hdr : cnode.params.dir = node.params.dir := rfl
  have hIp := installing_params A.mcodec A.rcodec node
  have hN : ∀ install cmds, ExecutorAPI.next A cnode cmds install =
      { ExecutorAPI.next A node cmds install with
          params := cnode.params } := by
    intro install cmds
    rw [hc]
    unfold ExecutorAPI.next
    simp only [hdr, hal]
    exact installing_with_params A.mcodec A.rcodec
      { node with
        mach := (ExecutorAPI.apply A node.params.dir.dir
          node.params.allotment node.mach node.recent cmds).1,
        recent := (ExecutorAPI.apply A node.params.dir.dir
          node.params.allotment node.mach node.recent cmds).2 }
      cnode.params hid install
  refine ⟨?_, ?_⟩
  · intro install cmds
    rw [hN]; rfl
  · intro hsize
    have hsz : cnode.params.size = node.params.size := hsize
    refine ⟨?_, ?_⟩
    · intro install cmds
      have hNp : (ExecutorAPI.next A node cmds install).params =
          node.params := by
        unfold ExecutorAPI.next; exact installing_params _ _ _ _
      simp only [ExecutorAPI.snapshotAfter, hN, hNp, hdr]
    · intro install cmds
      have hR : ExecutorAPI.recoveredAll A.mcodec A.rcodec node
          install = ExecutorAPI.recoveredAll A.mcodec A.rcodec cnode
          install := by
        unfold ExecutorAPI.recoveredAll
        rcases install with _ | ⟨h, cnts, snap⟩ <;> rfl
      simp only [ExecutorAPI.allResults, hdr, hR]
      rfl

abbrev Route (Machine Result Nonce : Type) :=
  ProofBuilder.Route (ExecutorAPI.Parameters Machine)
    (ExecutorAPI.Node Machine Result)
    (AbstractExecutor.ExtraState Private Machine)
      (AbstractExecutor.ExtraTransition Private)
    (AbstractExecutor.Node Machine Result) ExecutorAPI.Message
      ExecutorAPI.Context
    Nonce AbstractExecutor.Task Nat

def refinement {Machine Result Nonce : Type} (init0 : Machine)
    (crypto : Cryptosystem Nonce) : Route Machine Result Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra init0,
    refn := interpretNode,
    reftr := interpretTransition,
    measure := measure_,
    Invar := Invar }

def routes {Machine Result Nonce : Type} (init0 : Machine)
    (crypto : Cryptosystem Nonce) : Route Machine Result Nonce :=
  refinement init0 crypto

def privateCall {Nonce : Type} (crypto : Cryptosystem Nonce) :
    AbstractExecutor.PrivateCall :=
  {}

def program (A : ReplicationServiceAPI.App) [DecidableEq A.Machine]
    [DecidableEq A.Result] :
    NetworkAbstraction.Program (ExecutorAPI.Parameters A.Machine)
      (ExecutorAPI.Node A.Machine A.Result)
        ExecutorAPI.Message ExecutorAPI.Context :=
  { init := ExecutorImplementation.init,
    empty := ExecutorImplementation.empty,
    handle := ExecutorImplementation.handle A }

theorem programHandleValid {Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ExecutorAPI.Message) :
    ProofBuilder.ProgramHandleValid (program A)
      (ExecutorImplementation.interface A) crypto codec Eq Eq := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node input ctx honest signed time
  simp only [ProofBuilder.ProgramHandleValidAt, ProgramCodec.program, program,
    ExecutorImplementation.handle, ExecutorImplementation.handleHelper]
  refine ⟨?_, ?_, ?_, nofun, rfl⟩
  · split <;> simp
  · split <;> simp [ProofBuilder.TransmissionEncodingValidBuffer]
  · trivial

theorem codec_invertible :
    Codec.Invertible ExecutorImplementation.messageCodec := by
  intro msg
  cases msg
  decide

theorem interpretInit_ok_some {Machine : Type}
    (params : List (Option (ExecutorAPI.Parameters Machine)))
    (init0 : Machine) (id : Nat) (p : ExecutorAPI.Parameters Machine)
    (h1 : ParamsFull params) (hp : params[id]! = some p) :
    p.init = interpretInit params init0 ∧
      p.allotment = interpretAllotment params ∧
      p.dir = interpretDir params ∧ p.size = params.length ∧ p.id = id := by
  have hs : params[id]!.isSome = true := by simp [hp]
  have h := interpretInit_ok params init0 id h1 ⟨getElem!_some_lt hp, hs⟩
  simp only [hp, Option.get_some] at h
  exact h

theorem interpretNodes_getElem! {Parameters CNode Node Message : Type}
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (codec : Codec.Bytes Message) (params : List (Option Parameters))
    (st : EnumeratedNetwork.State CNode) (i : Nat) :
    (ProofBuilder.interpretNodes refn codec params st)[i]! =
      st.nodes[i]!.map (refn codec params st i) := by
  by_cases h : i < st.nodes.length
  · have h' :
        i < (ProofBuilder.interpretNodes refn codec params st).length := by
      simpa [ProofBuilder.interpretNodes] using h
    rw [getElem!_pos _ i h', getElem!_pos _ i h]
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · have h' :
        ¬ i < (ProofBuilder.interpretNodes refn codec params st).length := by
      simpa [ProofBuilder.interpretNodes] using h
    rw [getElem!_neg _ i h', getElem!_neg _ i h]
    rfl

theorem initNodes_getElem! {Parameters Node : Type}
    (init : Runtime.Initializer Parameters Node)
    (params : List (Option Parameters)) (i : Nat) :
    (EnumeratedNetwork.initNodes init params)[i]! = params[i]!.map init := by
  by_cases h : i < params.length
  · have h' : i < (EnumeratedNetwork.initNodes init params).length := by
      simpa [EnumeratedNetwork.initNodes] using h
    rw [getElem!_pos _ i h', getElem!_pos _ i h]
    simp only [EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · have h' : ¬ i < (EnumeratedNetwork.initNodes init params).length := by
      simpa [EnumeratedNetwork.initNodes] using h
    rw [getElem!_neg _ i h', getElem!_neg _ i h]
    rfl

theorem init_ok {Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ExecutorAPI.Message)
    (params : List (Option (ExecutorAPI.Parameters A.Machine)))
    (st : EnumeratedNetwork.State (ExecutorAPI.Node A.Machine A.Result))
    (h1 : ParamsFull params) (h2 : EnumeratedNetwork.Init (program A).init params st) :
    Invar codec params st ∧
    (let rte := refinement init0 crypto
     let ast :=
       ProofBuilder.interpretStateExtra codec params rte.refst rte.refn st
     AbstractExecutor.Init (Private := Private) (Result := A.Result) ast) := by
  have hst : st.nodes = EnumeratedNetwork.initNodes ExecutorImplementation.init params :=
      h2.2
  have hlen :
      st.nodes.length = params.length := by simp [hst, EnumeratedNetwork.initNodes]
  have hn : ∀ i : Nat, st.nodes[i]! = Option.map ExecutorImplementation.init
      params[i]! := by intro i; rw [hst, initNodes_getElem!]
  refine ⟨⟨hlen, ?_⟩, ?_⟩
  · intro i h
    have hi := hn i
    cases hp : params[i]! with
    | none => have := h.2; rw [hi, hp] at this; simp at this
    | some p => simp [hi, hp, ExecutorImplementation.init]
  · simp only [refinement, AbstractExecutor.Init,
      ProofBuilder.interpretStateExtra, interpretExtra, interpretExtraAt]
    have ha := interpretNodes_getElem! interpretNode codec params st
    · intro i node h
      have h := honestNode_iff_getElem!.1 h
      have hai := ha i
      cases hp : params[i]! with
      | none => rw [hai, hn i, hp] at h; simp at h
      | some p =>
        obtain ⟨e1, -, -, -, -⟩ := interpretInit_ok_some params init0 i p h1 hp
        simp [hai, hn i, hp, interpretNode, abs, AbstractExecutor.abstract,
          ExecutorImplementation.init, e1] at h
        rw [← h]
        simp [AbstractExecutor.initNode]

theorem publicAt_interpret {Machine : Type}
    (params : List (Option (ExecutorAPI.Parameters Machine))) (init0 : Machine)
    (h1 : ParamsFull params) : ProofBuilder.Params.PublicAt
      (fun p : ExecutorAPI.Parameters Machine => p.toPublicParameters)
      { init := interpretInit params init0, allotment := interpretAllotment
          params, dir := interpretDir params } params := by
  intro i p hp
  obtain ⟨e1, e4, e5, -, -⟩ :=
      interpretInit_ok_some params init0 i p h1 (honestNode_iff_getElem!.1 hp)
  exact ExecutorAPI.PublicParameters.ext e1 e4 e5

theorem some_get_map {α β : Type} (f : α → β) (o : Option α)
    (h : o.isSome = true) : some (f (o.get h)) = o.map f := by
  cases o
  · simp at h
  · rfl

theorem interpretNodes_abs {Machine Result : Type}
    (codec : Codec.Bytes ExecutorAPI.Message)
    (params : List (Option (ExecutorAPI.Parameters Machine)))
    (st : EnumeratedNetwork.State (ExecutorAPI.Node Machine Result)) :
    ProofBuilder.interpretNodes interpretNode codec params st =
      st.nodes.map (Option.map abs) := by
  apply List.ext_getElem
  · simp [ProofBuilder.interpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen,
      List.getElem_map, Fin.getElem_fin, interpretNode]
    split <;> simp_all

theorem queryOk {Nonce : Type} (A : ReplicationServiceAPI.App)
    (init0 : A.Machine) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ExecutorAPI.Message)
    (params : List (Option (ExecutorAPI.Parameters A.Machine)))
    (st : EnumeratedNetwork.State (ExecutorAPI.Node A.Machine A.Result))
    (id : NodeID) (evt : Event)
    (input : ProgramQuery.Input LazySignature) (h1 : ParamsFull params)
    (h2 : Invar codec params st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let rte := refinement init0 crypto
    let vx := AbstractExecutor.spec (Private := Private)
      (Message := ExecutorAPI.Message) (Nonce := Nonce) A
    let ast :=
      ProofBuilder.interpretStateExtra codec params rte.refst rte.refn st
    (vx.Qyp crypto codec (privateCall crypto)) ast id evt
      (ExecutorImplementation.interface A codec (st.nodes[id]!.get h3.2)
        input) := by
  intro rte vx ast
  have ha : ast.nodes[id]! = some (abs (st.nodes[id]!.get h3.2)) := by
    simp only [ast, rte, ProofBuilder.interpretStateExtra, refinement,
        interpretNodes_abs]
    rw [getElem!_pos (List.map (Option.map abs) st.nodes) id
        (by simpa using h3.1)]
    simp only [List.getElem_map]
    rw [some_get_map]
    exact congrArg _ (getElem!_pos st.nodes id h3.1).symm
  obtain ⟨hsz, hid, hal, hdi⟩ := invar_params codec params st id h1 h2 h3
  have hC := (concrete_agrees A (st.nodes[id]!.get h3.2)
    st.nodes.length).2 hsz.symm
  have hext : ast.extra.params.allotment =
      (st.nodes[id]!.get h3.2).params.allotment := by rw [hal]; rfl
  have hexd : ast.extra.params.dir = (st.nodes[id]!.get h3.2).params.dir := by
    rw [hdi]; rfl
  simp only [vx, AbstractExecutor.spec, AbstractExecutor.QueryValid]
  rw [ifHonest_of_honestNode (honestNode_iff_getElem!.2 ha)]
  have hl : ast.nodes.length = st.nodes.length := by
    simp [ast, ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]
  have hcn :
      AbstractExecutor.concrete ast.extra.params.dir ast.nodes.length id
        ast.extra.params.allotment (abs (st.nodes[id]!.get h3.2)) =
      AbstractExecutor.concrete (st.nodes[id]!.get h3.2).params.dir
        st.nodes.length (st.nodes[id]!.get h3.2).params.id
        (st.nodes[id]!.get h3.2).params.allotment
          (abs (st.nodes[id]!.get h3.2)) := by
    rw [hid, hext, hexd, hl]
  simp only [AbstractExecutor.QueryValidHelper,
    ExecutorImplementation.interface,
    ExecutorImplementation.interfaceHelper, hcn]
  exact ⟨fun install cmds => hC.1 install cmds,
    fun install cmds => hC.2 install cmds⟩

def stepNode {Nonce : Type} (A : ReplicationServiceAPI.App)
    (ctx : ExecutorAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : ExecutorAPI.Node A.Machine A.Result) :
    ExecutorAPI.Node A.Machine A.Result :=
  match l with
  | .timeout _ => n
  | _ => ExecutorAPI.next A n (ctx.cmds ()) (ctx.install ())

theorem nextState_nodes {Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ExecutorAPI.Message)
    (st : EnumeratedNetwork.State (ExecutorAPI.Node A.Machine A.Result))
    (tr : EnumeratedNetwork.Transition ExecutorAPI.Context Nonce) :
    (EnumeratedNetwork.nextState crypto addr ((program A).handle codec) st tr).nodes =
      match tr with
      | .global _ => st.nodes
      | .local_ dest ctx l =>
        if EnumeratedNetwork.TransitionOk st tr then
          st.nodes.set dest (st.nodes[dest]!.map (stepNode A ctx l))
        else st.nodes := by
  rcases tr with ⟨g⟩ | ⟨dest, ctx, l⟩
  · by_cases hok : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.global g : EnumeratedNetwork.Transition
            ExecutorAPI.Context Nonce)
    · simp only [EnumeratedNetwork.nextState, hok, not_true_eq_false, dite_false]
      cases g <;> rfl
    · simp only [EnumeratedNetwork.nextState, hok, not_false_eq_true, dite_true]
  · by_cases hok :
        EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l)
    · simp only [EnumeratedNetwork.nextState, hok, not_true_eq_false,
          dite_false, ↓reduceIte]
      rw [← some_get_map]
      congr 2
      simp only [program, ExecutorImplementation.handle,
        ExecutorImplementation.handleHelper, stepNode]
      cases l <;> rfl
      exact hok.2.1
    · simp only [EnumeratedNetwork.nextState, hok, not_false_eq_true,
          dite_true, ↓reduceIte]
      cases l <;> rfl

theorem getElem!_set_opt {α : Type} (l : List (Option α)) (d i : Nat)
    (v : Option α) :
    (l.set d v)[i]! = if d = i ∧ d < l.length then v else l[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split_ifs <;> simp_all
  omega

theorem stepNode_params {Nonce : Type} (A : ReplicationServiceAPI.App)
    (ctx : ExecutorAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : ExecutorAPI.Node A.Machine A.Result) :
    (stepNode A ctx l n).params = n.params := by
  cases l <;> simp [stepNode, ExecutorAPI.next, installing_params]

theorem step_agrees (A : ReplicationServiceAPI.App)
    (n : ExecutorAPI.Node A.Machine A.Result)
    (d : Runtime.Directory.Indexed) (i : NodeID) (a : SeqNum)
    (hd : n.params.dir = d) (hi : n.params.id = i)
    (ha : n.params.allotment = a) (cmds : List ExecutorAPI.Command)
    (install : ExecutorAPI.Install) :
    abs (ExecutorAPI.next A n cmds install) =
      AbstractExecutor.next A d i a (abs n) cmds install := by
  subst hd hi ha
  exact (concrete_agrees A n 0).1 install cmds

theorem nextNodes {Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ExecutorAPI.Message)
    (params : List (Option (ExecutorAPI.Parameters A.Machine)))
    (st : EnumeratedNetwork.State (ExecutorAPI.Node A.Machine A.Result))
    (tr : EnumeratedNetwork.Transition ExecutorAPI.Context Nonce) (h1 : ParamsFull params)
    (h2 : Invar codec params st) :
    (let st' := EnumeratedNetwork.nextState crypto addr ((program A).handle codec) st tr
     Invar codec params st') ∧
    (let rte := refinement init0 crypto
     let vx := AbstractExecutor.spec (Private := Private)
       (Message := ExecutorAPI.Message) (Nonce := Nonce) A
     let ast :=
       ProofBuilder.interpretStateExtra codec params rte.refst rte.refn st
     let atr : AbstractNetwork.Transition ExecutorAPI.Context Nonce
         (AbstractExecutor.ExtraTransition Private) :=
       { base := NetworkAbstraction.filterTransition st tr,
         abs := rte.reftr crypto codec params st tr }
     let st' := EnumeratedNetwork.nextState crypto addr ((program A).handle codec) st tr
     let ast' :=
       ProofBuilder.interpretStateExtra codec params rte.refst rte.refn st'
     ast'.extra = (ProofBuilder.next vx.Tickp
             (vx.extra' crypto codec (privateCall crypto))
             (vx.node' crypto codec (privateCall crypto)) ast atr).extra ∧
       ast'.nodes = (ProofBuilder.next vx.Tickp
             (vx.extra' crypto codec (privateCall crypto))
             (vx.node' crypto codec (privateCall crypto)) ast atr).nodes) := by
  have hN := nextState_nodes (addr := addr) A crypto codec st tr
  generalize hst' : EnumeratedNetwork.nextState crypto addr ((program A).handle codec) st tr =
      st'
  rw [hst'] at hN
  have hinv : ∀ (i : Nat) (n : ExecutorAPI.Node A.Machine A.Result),
      st.nodes[i]! = some n → params[i]! = some n.params := by
    intro i n hn
    have := h2.2 i ⟨getElem!_some_lt hn, by simp [hn]⟩
    rwa [getElem!_get_eq hn] at this
  have hpar : ∀ i : Nat, st'.nodes[i]!.map (·.params) =
      st.nodes[i]!.map (·.params) := by
    intro i
    rw [hN]
    rcases tr with ⟨g⟩ | ⟨dest, ctx, l⟩
    · rfl
    · simp only
      split
      · rw [getElem!_set_opt]
        split_ifs with hc
        · obtain ⟨rfl, -⟩ := hc
          simp [Option.map_map, Function.comp_def, stepNode_params]
        · rfl
      · rfl
  have hlen : st'.nodes.length = st.nodes.length := by
    rw [hN]; rcases tr with ⟨g⟩ | ⟨dest, ctx, l⟩
    · rfl
    · simp only; split <;> simp
  refine ⟨⟨hlen.trans h2.1, ?_⟩, ?_⟩
  · intro i h
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp h.2
    rw [getElem!_get_eq hn']
    have hp := hpar i
    rw [hn'] at hp
    cases hn : st.nodes[i]! with
    | none => rw [hn] at hp; simp at hp
    | some n =>
      rw [hn] at hp
      simp only [Option.map_some, Option.some.injEq] at hp
      rw [hp]; exact hinv i n hn
  · simp only [refinement, AbstractExecutor.spec,
      ProofBuilder.interpretStateExtra,
      interpretExtra, interpretExtraAt, interpretNodes_abs, interpretTransition,
      ProofBuilder.next]
    rcases tr with ⟨g⟩ | ⟨dest, ctx, l⟩
    · simp only [hN, not_true_eq_false, and_false, ↓reduceIte,
          AbstractExecutor.nextBase]
      unfold NetworkAbstraction.filterTransition
      split_ifs <;> cases g <;> simp
    · have hf : NetworkAbstraction.filterTransition st
          (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
              ExecutorAPI.Context Nonce) =
          EnumeratedNetwork.Transition.local_ dest ctx l := by
        simp [NetworkAbstraction.filterTransition]
      simp only [hf, not_true_eq_false, and_false, ↓reduceIte,
          AbstractExecutor.nextBase]
      refine ⟨trivial, ?_⟩
      have hparid :
          ∀ (i : Nat) (n : ExecutorAPI.Node A.Machine A.Result),
          st.nodes[i]! = some n → n.params.id = i := by
        intro i n hn
        have hp := hinv i n hn
        have hh := honestNode_iff_getElem!.2 hp
        exact (h1 i i _ _ hh hh).2.2.2.2
      have hparal :
          ∀ (i : Nat) (n : ExecutorAPI.Node A.Machine A.Result),
          st.nodes[i]! = some n →
            n.params.allotment = interpretAllotment params :=
        fun i n hn =>
          (interpretInit_ok_some params init0 i n.params h1 (hinv i n hn)).2.1
      have hpardir :
          ∀ (i : Nat) (n : ExecutorAPI.Node A.Machine A.Result),
          st.nodes[i]! = some n → n.params.dir = interpretDir params :=
        fun i n hn =>
          (interpretInit_ok_some params init0 i n.params h1 (hinv i n hn)).2.2.1
      apply List.ext_getElem
      · simp [ProofBuilder.nextNodes, hlen]
      · intro i hi1 hi2
        have hi : i < st.nodes.length := by simpa [hlen] using hi1
        simp only [List.getElem_map, ProofBuilder.nextNodes,
          Dafny.Seq.getElem_gen, Fin.getElem_fin]
        rw [← getElem!_pos st'.nodes i (by omega), ← getElem!_pos st.nodes i hi]
        cases hn : st.nodes[i]! with
        | none =>
          have hp := hpar i
          rw [hn] at hp
          simp only [Option.map_none, Option.map_eq_none_iff] at hp
          simp [hp]
        | some n =>
          simp only [Option.map_some, AbstractExecutor.nextNode]
          rw [hN]
          simp only
          by_cases hok :
              EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l)
          · simp only [hok, ↓reduceIte]
            rw [getElem!_set_opt]
            by_cases hdi : dest = i
            · subst hdi
              simp
                  only [hi, and_self, ↓reduceIte, hn, Option.map_some, true_and]
              cases l with
              | timeout time => simp [stepNode]
              | interrupt =>
                simp [stepNode, step_agrees A n _ dest _
                  (hpardir dest n hn) (hparid dest n hn) (hparal dest n hn)]
              | message created src msg presigs =>
                simp [stepNode, step_agrees A n _ dest _
                  (hpardir dest n hn) (hparid dest n hn) (hparal dest n hn)]
            · simp [hdi, hn]
          · simp only [hok, ↓reduceIte, hn]
            by_cases hdi : dest = i
            · subst hdi
              cases l with
              | timeout time => simp
              | interrupt => exact absurd ⟨hi, by simp [hn], trivial⟩ hok
              | message created src msg presigs =>
                exact absurd ⟨hi, by simp [hn], trivial⟩ hok
            · simp [hdi]

theorem reachable {Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ExecutorAPI.Message)
    (params : List (Option (ExecutorAPI.Parameters A.Machine)))
    (h0 : ProofBuilder.Params.Agree
      (fun p : ExecutorAPI.Parameters A.Machine => p.toPublicParameters) params)
    (hI : ExecutorImplementation.implParamsOk params) :
    ProofBuilder.ReducedConditions crypto addr codec params (refinement init0 crypto)
      (ProofBuilder.networkProgram (ExecutorImplementation.leaf A init0))
      (ExecutorImplementation.interface A)
      (AbstractExecutor.spec (Private := Private)
          (Message := ExecutorAPI.Message) (Nonce := Nonce) A)
      (privateCall crypto) none := by
  have h : ParamsFull params := ParamsFull.of_agree h0 hI
  have hprog : ProofBuilder.networkProgram
      (ExecutorImplementation.leaf A init0) =
      program A := rfl
  refine ⟨Orders.nat_spec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact ProofBuilder.relation_eq
  ·
    exact ProofBuilder.queryValidCompatible_eq _
  · rw [hprog]
    exact programHandleValid A crypto codec
  ·
    intro st
    refine ⟨fun _ => trivial, ?_⟩
    intro hinit
    rw [hprog] at hinit
    exact ⟨(init_ok A init0 crypto codec params st h hinit).1,
      publicAt_interpret params init0 h,
      (init_ok A init0 crypto codec params st h hinit).2⟩
  ·
    intro st id evt hh
    rw [hprog] at hh
    have hinv := (init_ok A init0 crypto codec params st h hh.1).1
    exact queryOk A init0 crypto codec params st id evt _ h hinv hh.2
  ·
    intro st tr ⟨hinv, _⟩
    exact nextNodes A init0 crypto codec params st tr h hinv
  ·
    intro st tr id evt hh _
    rw [hprog]
    have hinv' := (nextNodes (addr := addr) A init0 crypto codec params st tr h hh.1).1
    have hsome := ProofBuilder.nextState_map_isSome crypto
      addr ((program A).handle codec) st tr
    generalize EnumeratedNetwork.nextState crypto addr ((program A).handle codec) st tr = st'
      at hinv' hsome ⊢
    have hlen : st'.nodes.length = st.nodes.length := by
      simpa using congrArg List.length hsome
    have hs' : st'.nodes[id]!.isSome = true := by
      have : (st'.nodes.map Option.isSome)[id]! =
          (st.nodes.map Option.isSome)[id]! := by rw [hsome]
      rw [getElem!_pos (st'.nodes.map Option.isSome) id
        (by simpa [hlen] using hh.2.1),
        getElem!_pos (st.nodes.map Option.isSome) id
          (by simpa using hh.2.1)] at this
      simp only [List.getElem_map] at this
      rw [getElem!_pos st'.nodes id (by rw [hlen]; exact hh.2.1), this,
        ← getElem!_pos st.nodes id hh.2.1]
      exact hh.2.2.1
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
    have hq := queryOk A init0 crypto codec params st' id evt
      { sys := { sign :=
                  (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
                  st.sched.signed
                  (if id ∈
                      st.sched.donet then st.sched.donet.get! id else 0)).sign,
                 verify :=
                  (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
                  st'.sched.signed
                  (if id ∈ st'.sched.donet then
                      st'.sched.donet.get! id else 0)).verify, hash :=
                          crypto.hash },
        evt := evt }
      h hinv' ⟨by rw [hlen]; exact hh.2.1, hs'⟩
    simp only [hn']
    rw [getElem!_get_eq hn'] at hq
    exact hq
  ·
    intro atask st tr _
    exact Or.inl trivial

abbrev Leaf (Machine Result Nonce : Type) :=
  ProofBuilder.Leaf (ExecutorAPI.Node Machine Result) Nonce Nat
    (AbstractExecutor.sig AbstractExecutor.PrivateCall Private Machine Result
      ExecutorAPI.Message)

noncomputable def proof {Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    Leaf A.Machine A.Result Nonce :=
  { prog := ExecutorImplementation.leaf A init0,
    spec := AbstractExecutor.proofSpec A,
    priv := privateCall,
    rte := fun crypto _ => routes init0 crypto,
    ImplParamsOk := fun _ => ExecutorImplementation.implParamsOk }

theorem proof_ok {Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    ProofBuilder.LeafOk (proof (Nonce := Nonce) A init0) := by
  refine ⟨codec_invertible, ?_, ?_, ?_⟩
  ·
    intro codec pp input hto
    rcases input with ⟨sys, env, ctx, evt⟩
    cases evt with
    | timeout time => rfl
    | interrupt => exact hto.elim
    | message msg sigs => exact hto.elim
  ·
    intro pp node hempty
    simpa [ProofBuilder.networkProgram, proof, ExecutorImplementation.leaf,
      ExecutorImplementation.empty] using hempty
  · intro crypto addr codec params hI ⟨hok, _⟩
    exact reachable A init0 crypto codec params hok hI

theorem proof_from {Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    ProofBuilderImplementation.LeafFrom
      (fun _ => ExecutorImplementation.implParamsOk)
      (proof (Nonce := Nonce) A init0) :=
  ⟨proof_ok A init0, fun _ _ h => h⟩

end ExecutorRemoveNetwork
