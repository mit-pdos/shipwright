import Framework.Link.Spec
import Framework.Linkaux.ZeroExtensionRanks

open Runtime (NodeID Event PublicKey)
open EnumeratedNetwork (Cryptosystem)
open ZeroExtensionRanks

namespace ZeroExtensionSpec

inductive Seat (N : Type) where
  | member (n : N)
  | zero

structure Extra (E Pub : Type) where
  a : E
  pub : Pub × Runtime.Directory
  dir : Runtime.Members

abbrev PrivateCall (PC : Type) := Runtime.Members × (Runtime.Directory → PC)

def toPublic {PP Pub : Type} (toPublicA : PP → Pub)
    (r : ZeroExtensionProgram.Record PP Pub) : Pub × Runtime.Directory :=
  (match r.role with
   | .inl p => toPublicA p
   | .inr pub => pub, r.members)

abbrev sig {PP PC M : Type} (S : ProofBuilder.Sig PP PC M) :
    ProofBuilder.Sig (ZeroExtensionProgram.Record PP S.Pub)
      (PrivateCall PC) M where
  ExtraState := Extra S.ExtraState S.Pub
  ExtraTransition := S.ExtraTransition
  Node := Seat S.Node
  Context := S.Context
  Query := Option S.Query
  Task := S.Task
  ctxNonempty := S.ctxNonempty
  Pub := S.Pub × Runtime.Directory
  toPublic := toPublic S.toPublic
  paramsOf := fun e => e.pub

section
variable (d : Runtime.Members) (dA : Runtime.Directory)

def projParams {PP Pub : Type}
    (params : List (Option (ZeroExtensionProgram.Record PP Pub))) : List
      (Option PP) :=
  List.ofFn (n := dA.size) fun i =>
    match params[toFull d dA i]? with
    | some (some r) => r.member?
    | _ => none

def projSeats {N : Type} (nodes : List (Option (Seat N))) : List (Option N) :=
  List.ofFn (n := dA.size) fun i =>
    match nodes[toFull d dA i]? with
    | some (some (.member n)) => some n
    | _ => none

def projLocal {NN : Type} (l : EnumeratedNetwork.LocalTransition NN) :
    EnumeratedNetwork.LocalTransition NN :=
  match l with
  | .message c src msg ps => .message c (srcOf d dA src) msg ps
  | .timeout t => .timeout t
  | .interrupt => .interrupt

def projBase {C NN : Type} (tr : EnumeratedNetwork.Transition C NN) :
    EnumeratedNetwork.Transition C NN :=
  match tr with
  | .global g => .global g
  | .local_ dest ctx l =>
    match toMember d dA dest with
    | some i => .local_ i ctx (projLocal d dA l)
    | none => .global .noop

def liftNodes {N CN : Type} (aNodes : List (Option N))
    (cNodes : List (Option (ZeroExtensionProgram.Node CN))) : List
      (Option (Seat N)) :=
  List.ofFn (n := d.size) fun j =>
    match toMember d dA j with
    | some i => (aNodes[i]?).bind (Option.map Seat.member)
    | none =>
      match cNodes[j]? with
      | some (some _) => some .zero
      | _ => none

end

def isNoop {C NN : Type} (tr : EnumeratedNetwork.Transition C NN) : Bool :=
  match tr with
  | .global .noop => true
  | _ => false

section
variable {PP PC M : Type} {S : ProofBuilder.Sig PP PC M} {NN : Type}

def projAbs (st : (sig S).State) : S.State :=
  { stable := st.stable, delay := st.delay, time := st.time,
    extra := st.extra.a,
    nodes := projSeats st.extra.dir st.extra.pub.2 st.nodes }

def projAtr (st : (sig S).State) (tr : (sig S).Transition NN) :
    S.Transition NN :=
  { base := projBase st.extra.dir st.extra.pub.2 tr.base, abs := tr.abs }

def memberCryptoOf (crypto : Cryptosystem NN)
  (st : (sig S).State) : Cryptosystem NN :=
  memberCryptoAt st.extra.dir crypto st.extra.pub.2

def SeatsOk {N : Type} (d : Runtime.Members) (dA : Runtime.Directory)
    (nodes : List (Option (Seat N))) : Prop :=
  nodes.length = d.size ∧
  ∀ j s, nodes[j]? = some (some s) →
    ((∃ n, s = .member n) ↔ (toMember d dA j).isSome)

def optEqv {Q : Type} (eqv : Q → Q → Prop) : Option Q → Option Q → Prop
  | some a, some b => eqv a b
  | none, none => True
  | _, _ => False

def Init (vx : ProofBuilder.Vertex S NN) (pc : PrivateCall PC)
    (params : List (Option (ZeroExtensionProgram.Record PP S.Pub)))
    (st : (sig S).State) : Prop :=
  st.extra.dir = pc.1 ∧ SeatsOk st.extra.dir st.extra.pub.2 st.nodes ∧
  ProofBuilder.InitAt (projParams st.extra.dir st.extra.pub.2 params)
    (vx.Init (pc.2 st.extra.pub.2)
      (projParams st.extra.dir st.extra.pub.2 params)) (projAbs st)

def Qyp (vx : ProofBuilder.Vertex S NN) : (sig S).QueryP NN :=
  fun crypto codec pc st id evt q =>
    match q, toMember st.extra.dir st.extra.pub.2 id with
    | some qa, some i =>
      vx.Qyp (memberCryptoOf crypto st) codec (pc.2 st.extra.pub.2)
          (projAbs st) i evt qa ∧
      ∀ qb, vx.Eqvqy qa qb →
        vx.Qyp (memberCryptoOf crypto st) codec (pc.2 st.extra.pub.2)
          (projAbs st) i evt qb
    | none, some _ => False
    | some _, none => False
    | _, _ => True

def extra' (vx : ProofBuilder.Vertex S NN) : (sig S).ExtraStep NN :=
  fun crypto codec pc st tr =>
    if isNoop (projAtr st tr).base then st.extra
    else
      { st.extra with
        a := vx.extra' (memberCryptoOf crypto st) codec (pc.2 st.extra.pub.2)
          (projAbs st) (projAtr st tr) }

def node' (vx : ProofBuilder.Vertex S NN) : (sig S).NodeStep NN :=
  fun crypto codec pc st tr id s =>
    match s with
    | .zero => .zero
    | .member n =>
      if isNoop (projAtr st tr).base then .member n
      else
        match toMember st.extra.dir st.extra.pub.2 id with
        | some i =>
          .member
            (vx.node' (memberCryptoOf crypto st) codec (pc.2 st.extra.pub.2)
            (projAbs st) (projAtr st tr) i n)
        | none => .member n

def vertex (vx : ProofBuilder.Vertex S NN) :
    ProofBuilder.Vertex (sig S) NN where
  ctx0 := vx.ctx0
  Eqvctx := vx.Eqvctx
  Eqvqy := optEqv vx.Eqvqy
  Init := Init vx
  Tickp := fun st => vx.Tickp (projAbs st)
  Qyp := Qyp vx
  extra' := extra' vx
  node' := node' vx
  Fair := fun crypto codec pc task st tr =>
    vx.Fair (memberCryptoOf crypto st) codec (pc.2 st.extra.pub.2) task
      (projAbs st)
      (projAtr st tr)

def contextStep (cs : S.ContextStep NN) : (sig S).ContextStep NN :=
  match cs with
  | none => none
  | some C => some fun crypto codec pc st tr =>
      C (memberCryptoOf crypto st) codec (pc.2 st.extra.pub.2) (projAbs st)
        (projAtr st tr)

theorem contextStepAt (cs : S.ContextStep NN) (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (pc : PrivateCall PC) (st : (sig S).State)
    (tr : (sig S).Transition NN) :
    ProofBuilder.ContextStepAt (contextStep cs) crypto codec pc st tr ↔
      ProofBuilder.ContextStepAt cs (memberCryptoOf crypto st) codec
        (pc.2 st.extra.pub.2) (projAbs st) (projAtr st tr) := by
  cases cs <;> rfl

end

theorem optEqv_relation {Q : Type} {eqv : Q → Q → Prop}
    (h : Equivalence_.Relation eqv) : Equivalence_.Relation (optEqv eqv) := by
  obtain ⟨hs, ht⟩ := h
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · cases x <;> cases y <;> simp [optEqv, hs]
  · cases x <;> cases y <;> cases z <;> simp [optEqv]
    exact fun a b => ht _ _ _ ⟨a, b⟩

theorem qyp_compatible {PP PC M NN : Type} {S : ProofBuilder.Sig PP PC M}
    (vx : ProofBuilder.Vertex S NN) (h : Equivalence_.Relation vx.Eqvqy)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (pc : PrivateCall PC) :
    ProofBuilder.QueryValidCompatible (optEqv vx.Eqvqy)
      (Qyp vx crypto codec pc) := by
  obtain ⟨hs, ht⟩ := h
  intro st id evt q q' he
  rcases q with _ | a <;> rcases q' with _ | b <;> simp only [optEqv] at he
  · exact Iff.rfl
  · rcases hv : toMember st.extra.dir st.extra.pub.2 id with _ | i
    · simp only [Qyp, hv]
    · simp only [Qyp, hv]
      constructor
      · rintro ⟨-, hc⟩
        exact ⟨hc b he, fun c hbc => hc c (ht _ _ _ ⟨he, hbc⟩)⟩
      · rintro ⟨-, hc⟩
        have hba := (hs a b).1 he
        exact ⟨hc a hba, fun c hac => hc c (ht _ _ _ ⟨hba, hac⟩)⟩

section
variable {d : Runtime.Members} {dA : Runtime.Directory}

@[simp] theorem projSeats_length {N : Type} (nodes : List (Option (Seat N))) :
    (projSeats d dA nodes).length = dA.size := by
  simp [projSeats]

@[simp] theorem projParams_length {PP Pub : Type}
    (params : List (Option (ZeroExtensionProgram.Record PP Pub))) :
    (projParams d dA params).length = dA.size := by
  simp [projParams]

@[simp] theorem liftNodes_length {N CN : Type} (aNodes : List (Option N))
    (cNodes : List (Option (ZeroExtensionProgram.Node CN))) :
    (liftNodes d dA aNodes cNodes).length = d.size := by
  simp [liftNodes]

theorem projSeats_getElem? {N : Type} (nodes : List (Option (Seat N)))
    (i : Nat) : (projSeats d dA nodes)[i]? =
      if i < dA.size then
        some (match nodes[toFull d dA i]? with
          | some (some (.member n)) => some n
          | _ => none)
      else none := by
  unfold projSeats
  split_ifs with h
  · simp [h]
  · simp [h]

theorem liftNodes_getElem? {N CN : Type} (aNodes : List (Option N))
    (cNodes : List (Option (ZeroExtensionProgram.Node CN))) (j : Nat) :
    (liftNodes d dA aNodes cNodes)[j]? =
      if j < d.size then
        some (match toMember d dA j with
          | some i => (aNodes[i]?).bind (Option.map Seat.member)
          | none =>
            match cNodes[j]? with
            | some (some _) => some .zero
            | _ => none)
      else none := by
  unfold liftNodes
  split_ifs with h
  · simp [h]
  · simp [h]

theorem projSeats_liftNodes (hs : Sub dA d) {N CN : Type}
    (aNodes : List (Option N))
      (cNodes : List (Option (ZeroExtensionProgram.Node CN)))
    (hl : aNodes.length = dA.size) :
    projSeats d dA (liftNodes d dA aNodes cNodes) = aNodes := by
  apply List.ext_getElem?
  intro i
  rw [projSeats_getElem?]
  split_ifs with hi
  · rw [liftNodes_getElem?, ite_eq_left (toFull_lt hs hi),
    toMember_toFull hs hi]
    have hi' : i < aNodes.length := hl ▸ hi
    simp only [List.getElem?_eq_getElem hi']
    rcases aNodes[i] with _ | n <;> rfl
  · rw [List.getElem?_eq_none (by omega)]

end

end ZeroExtensionSpec
