import PB.LB.Spec
import PB.LB.Properties
import PB.Properties
import Async.Link.ParamsProof
import PB.LB.Implementation
import Async.Link.Spec
import Async.Link.AbstractProof
import Async.Pbftaux.Spec.AbstractProtocol2Sum
import Framework.HonestNodeProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.LBRestriction

abbrev X2 := JoinProgram2Sum.X2

abbrev rd := AbstractPB.contextReader

abbrev propose := PBImplementation.Message.propose

abbrev PSig :=
  AbstractPB.sig PBAPI.Context AbstractPB.PrivateCall PBImplementation.Message

abbrev CSig := AbstractProtocol2Sum.sig PSig PSig

abbrev ASig := AbstractLB.sig AbstractLB.PrivateCall LBImplementation.Message

abbrev Message := LBImplementation.Message

abbrev State := CSig.State

abbrev Transition (Nonce : Type) :=
  AbstractNetwork.Transition LBAPI.Context Nonce CSig.ExtraTransition

abbrev Query := CSig.Query

noncomputable def cvx {Nonce : Type} : ProofBuilder.Vertex CSig Nonce :=
  AbstractProtocol2Sum.spec (AbstractPB.spec rd propose)
    (AbstractPB.spec rd propose)

abbrev fn := LBImplementation.context (M := Message)

noncomputable def restricted {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (tr : Transition Nonce)
    (query : Option Query) : CSig.Transition Nonce :=
  { base := ProofBuilder.restrictTransition fn crypto codec
      (cvx (Nonce := Nonce)).ctx0 query tr.base,
    abs := tr.abs }

noncomputable abbrev child1 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) : AbstractPB.Transition PBAPI.Context Nonce :=
  AbstractProtocol2Sum.transition1 codec (cvx (Nonce := Nonce)).ctx0 st
    (restricted crypto codec tr query)

noncomputable abbrev child2 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) : AbstractPB.Transition PBAPI.Context Nonce :=
  AbstractProtocol2Sum.transition2 codec (cvx (Nonce := Nonce)).ctx0 st
    (restricted crypto codec tr query)

def Fires {Nonce : Type} (crypto : Cryptosystem Nonce) (s : AbstractPB.State)
    (t : AbstractPB.Transition PBAPI.Context Nonce) : Prop :=
  ∃ i x, s.nodes[i]! = some x ∧ AbstractPB.nextNode rd crypto s t i x ≠ x

noncomputable def proposed {Nonce : Type} (s : AbstractPB.State)
    (t : AbstractPB.Transition PBAPI.Context Nonce) : Option AbstractPB.Value :=
  if AbstractPB.nextExtra rd s t ≠ s.extra then
    (AbstractPB.nextExtra rd s t).proposal
  else
    none

def interpretExtra (codec : Codec.Bytes Message) (st : State) :
    AbstractLB.ExtraState :=
  { sender := st.extra.first.sender,
    proposal := st.extra.first.proposal.map (·.1) }

def interpretNode (codec : Codec.Bytes Message) (st : State) (id : NodeID)
    (node : CSig.Node) : AbstractLB.Node :=
  { echoed1 := node.first.echoed, locked := node.second.echoed,
    cert := node.second.cert }

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message) (st : State)
    (tr : Transition Nonce) (query : Option Query) :
    AbstractLB.ExtraTransition :=
  { first :=
      match proposed (AbstractProtocol2Sum.state1 st)
          (child1 crypto codec st tr query) with
      | some (v, p) => .propose v p
      | none =>
        if Fires crypto (AbstractProtocol2Sum.state1 st)
            (child1 crypto codec st tr query) then tr.abs.first else .noop,
    second :=
      if Fires crypto (AbstractProtocol2Sum.state2 st)
          (child2 crypto codec st tr query) then tr.abs.second else .noop }

def measure_ (codec : Codec.Bytes Message) (task : AbstractLB.Task)
    (st : State) : Nat × ProofBuilder.AbstractTask CSig.Task :=
  match st.nodes[st.extra.first.sender]? with
  | some (some x) =>
    if x.first.cert = none then (3, .extraF (.first .certifyF))
    else if st.extra.second.proposal = none then (2, .extraF (.first .notifyF))
    else if x.second.cert = none then (1, .extraF (.second .certifyF))
    else (0, .extraF (.second .certifyF))
  | _ => (0, .extraF (.first .certifyF))

def Invar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) : Prop :=
  (∀ v ts, AbstractPB.HonestSender (AbstractProtocol2Sum.state1 st) →
    st.extra.second.proposal = some (v, ts) →
    ts = crypto.combined ((AbstractProtocol2Sum.codec1 codec).enc
      (propose v ByteArray.empty)) ∧
    AbstractPB.Certifiable crypto (AbstractProtocol2Sum.state1 st)
      (v, ByteArray.empty)) ∧
  (∀ x, HonestNode st.nodes st.extra.first.sender x →
    x.first.notified = true → st.extra.second.proposal.isSome = true) ∧
  (∀ i x, HonestNode st.nodes i x →
    st.extra.second.sender = st.extra.first.sender) ∧
  (∀ v p, AbstractPB.HonestSender (AbstractProtocol2Sum.state1 st) →
    st.extra.first.proposal = some (v, p) → p = ByteArray.empty) ∧
  (∀ x vp, HonestNode st.nodes st.extra.first.sender x →
    x.first.cert = some vp → st.extra.first.proposal = some vp)

abbrev Edge (Nonce : Type) :=
  ProofBuilder.AbstractEdge CSig.ExtraState ASig.ExtraState
    CSig.ExtraTransition ASig.ExtraTransition CSig.Node ASig.Node Message
    CSig.Query ASig.Context Nonce CSig.Task ASig.Task Nat

noncomputable def refinement {Nonce : Type}
    (aparams : List (Option LBAPI.Parameters)) (crypto : Cryptosystem Nonce) :
    Edge Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition,
    measure := measure_,
    Invar := Invar }

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Edge Nonce Nat CSig ASig :=
  { ref := fun _ aparams crypto => refinement aparams crypto,
    cspec :=
      { ParamsOk := ProofBuilder.TreeFrom2ParamsOk
            (ProofBuilder.Params.Agree PBAPI.Parameters.sender)
            (ProofBuilder.Params.Agree PBAPI.Parameters.sender),
        vx := AbstractProtocol2Sum.spec (AbstractPB.spec rd propose)
          (AbstractPB.spec rd propose) },
    aspec := AbstractLB.proofSpec,
    apcall := fun _ => {},
    prog := LBImplementation.edge,
    cContextStep :=
      AbstractProtocol2Sum.contextStep (AbstractPB.spec rd propose)
      (AbstractPB.spec rd propose) (AbstractPB.contextStep rd)
      (AbstractPB.contextStep rd) }

def absNode (node : CSig.Node) : AbstractLB.Node :=
  { echoed1 := node.first.echoed, locked := node.second.echoed,
    cert := node.second.cert }

abbrev interp (codec : Codec.Bytes Message) (st : State) : AbstractLB.State :=
  ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st

theorem semiInterpretNodes_eq (codec : Codec.Bytes Message) (st : State) :
    ProofBuilder.semiInterpretNodes interpretNode codec st =
      st.nodes.map (Option.map absNode) := by
  apply List.ext_getElem
  · simp [ProofBuilder.semiInterpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
      List.getElem_map, Fin.getElem_fin]
    split <;> simp_all [interpretNode, absNode]

theorem interp_nodes (codec : Codec.Bytes Message) (st : State) :
    (interp codec st).nodes = st.nodes.map (Option.map absNode) :=
  semiInterpretNodes_eq codec st

theorem nodes1_eq {N1 N2 : Type} (nodes : List (Option (X2 N1 N2))) :
    AbstractProtocol2Sum.nodes1 nodes = nodes.map (Option.map (·.first)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [AbstractProtocol2Sum.nodes1, Dafny.Seq.getElem_gen,
      List.getElem_map, Fin.getElem_fin]
    split <;> simp_all

theorem nodes2_eq {N1 N2 : Type} (nodes : List (Option (X2 N1 N2))) :
    AbstractProtocol2Sum.nodes2 nodes = nodes.map (Option.map (·.second)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [AbstractProtocol2Sum.nodes2, Dafny.Seq.getElem_gen,
      List.getElem_map, Fin.getElem_fin]
    split <;> simp_all

theorem nodes1_getElem? {N1 N2 : Type} (nodes : List (Option (X2 N1 N2)))
    (i : Nat) : (AbstractProtocol2Sum.nodes1 nodes)[i]? =
      nodes[i]?.map (Option.map (·.first)) := by
  rw [nodes1_eq, List.getElem?_map]

theorem nodes2_getElem? {N1 N2 : Type} (nodes : List (Option (X2 N1 N2)))
    (i : Nat) : (AbstractProtocol2Sum.nodes2 nodes)[i]? =
      nodes[i]?.map (Option.map (·.second)) := by
  rw [nodes2_eq, List.getElem?_map]

theorem getElem!_some {T : Type} {l : List (Option T)} {i : Nat} {x : T}
    (h : l[i]! = some x) : HonestNode l i x :=
  honestNode_iff_getElem!.2 h

theorem state1_getElem! (st : State) (i : Nat) (n : CSig.Node)
    (h : st.nodes[i]! = some n) :
    (AbstractProtocol2Sum.state1 st).nodes[i]! = some n.first := by
  show (AbstractProtocol2Sum.nodes1 st.nodes)[i]! = _
  rw [AbstractProtocol2Sum.nodes1_getElem!, h]
  rfl

theorem state2_getElem! (st : State) (i : Nat) (n : CSig.Node)
    (h : st.nodes[i]! = some n) :
    (AbstractProtocol2Sum.state2 st).nodes[i]! = some n.second := by
  show (AbstractProtocol2Sum.nodes2 st.nodes)[i]! = _
  rw [AbstractProtocol2Sum.nodes2_getElem!, h]
  rfl

theorem honestSender_iff (codec : Codec.Bytes Message) (st : State) :
    AbstractLB.HonestSender (interp codec st) ↔
      ∃ s, HonestNode (AbstractProtocol2Sum.state1 st).nodes
        (AbstractProtocol2Sum.state1 st).extra.sender s := by
  simp only [AbstractLB.HonestSender, interp_nodes,
    AbstractProtocol2Sum.state1, nodes1_eq, honestNode_map]
  constructor
  · rintro ⟨_, n, hn, -⟩
    exact ⟨_, n, hn, rfl⟩
  · rintro ⟨_, n, hn, -⟩
    exact ⟨_, n, hn, rfl⟩

theorem dishonest_eq1 (codec : Codec.Bytes Message) (st : State) :
    AbstractPB.dishonest (AbstractProtocol2Sum.state1 st) =
      AbstractLB.dishonest (interp codec st) := by
  simp only [AbstractPB.dishonest, AbstractLB.dishonest, interp_nodes,
    AbstractProtocol2Sum.state1, nodes1_eq, List.length_map,
    List.getElem?_map]
  apply Finset.filter_congr
  intro i _
  cases st.nodes[i]? with
  | none => simp
  | some o => cases o <;> simp

theorem dishonest_eq2 (codec : Codec.Bytes Message) (st : State) :
    AbstractPB.dishonest (AbstractProtocol2Sum.state2 st) =
      AbstractLB.dishonest (interp codec st) := by
  simp only [AbstractPB.dishonest, AbstractLB.dishonest, interp_nodes,
    AbstractProtocol2Sum.state2, nodes2_eq, List.length_map,
    List.getElem?_map]
  apply Finset.filter_congr
  intro i _
  cases st.nodes[i]? with
  | none => simp
  | some o => cases o <;> simp

theorem echoers_eq1 (codec : Codec.Bytes Message) (st : State)
    (vp : AbstractPB.Value) :
    AbstractPB.echoers (AbstractProtocol2Sum.state1 st) vp =
      AbstractLB.echoers1 (interp codec st) vp := by
  simp only [AbstractPB.echoers, AbstractLB.echoers1, interp_nodes,
    AbstractProtocol2Sum.state1, nodes1_eq, List.length_map, honestNode_map]
  apply Finset.filter_congr
  intro i _
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, h⟩
    exact ⟨_, ⟨n, hn, rfl⟩, h⟩
  · rintro ⟨_, ⟨n, hn, rfl⟩, h⟩
    exact ⟨_, ⟨n, hn, rfl⟩, h⟩

theorem echoers_eq2 (codec : Codec.Bytes Message) (st : State)
    (vp : AbstractPB.Value) :
    AbstractPB.echoers (AbstractProtocol2Sum.state2 st) vp =
      AbstractLB.lockers (interp codec st) vp := by
  simp only [AbstractPB.echoers, AbstractLB.lockers, interp_nodes,
    AbstractProtocol2Sum.state2, nodes2_eq, List.length_map, honestNode_map]
  apply Finset.filter_congr
  intro i _
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, h⟩
    exact ⟨_, ⟨n, hn, rfl⟩, h⟩
  · rintro ⟨_, ⟨n, hn, rfl⟩, h⟩
    exact ⟨_, ⟨n, hn, rfl⟩, h⟩

theorem lockable_iff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (vp : AbstractPB.Value) :
    AbstractPB.Certifiable crypto (AbstractProtocol2Sum.state1 st) vp ↔
      AbstractLB.Lockable crypto (interp codec st) vp := by
  unfold AbstractPB.Certifiable AbstractLB.Lockable
  rw [echoers_eq1 codec, dishonest_eq1 codec]

theorem deliverable_iff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (vp : AbstractPB.Value) :
    AbstractPB.Certifiable crypto (AbstractProtocol2Sum.state2 st) vp ↔
      AbstractLB.Deliverable crypto (interp codec st) vp := by
  unfold AbstractPB.Certifiable AbstractLB.Deliverable
  rw [echoers_eq2 codec, dishonest_eq2 codec]

theorem wrapped_local {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (cx : CSig.Context)
    (l : Network.LocalTransition Nonce)
    (h : AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
      (restricted crypto codec tr query).base = .local_ d cx l) :
    ∃ ctx, tr.base = .local_ d ctx l ∧
      ((∃ x, st.nodes[d]! = some x) → ∀ q, query = some q →
        cx = { first := LBImplementation.context1 ctx,
               second := LBImplementation.context2 q }) := by
  rcases tr with ⟨⟨g⟩ | ⟨dest, ctx, l0⟩, abs⟩
  · simp [restricted, ProofBuilder.restrictTransition,
      AbstractProtocol2Sum.wrapTransition] at h
  · simp only [restricted, ProofBuilder.restrictTransition,
      AbstractProtocol2Sum.wrapTransition] at h
    split_ifs at h with hp
    · simp only [Network.Transition.local_.injEq] at h
      obtain ⟨rfl, h2, rfl⟩ := h
      refine ⟨ctx, rfl, fun _ q hq => ?_⟩
      subst hq
      rw [← h2]
      rfl
    · simp only [Network.Transition.local_.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      refine ⟨ctx, rfl, fun ⟨x, hx⟩ => absurd ?_ hp⟩
      have hl : dest < st.nodes.length := by
        by_contra hc
        rw [getElem!_neg st.nodes _ hc] at hx
        exact absurd hx (by simp)
      exact ⟨hl, by simp [hx]⟩

theorem lockstep1_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (tr : Network.Transition (X2 C1 C2) NN) (d : Nat) (c : C1)
    (l' : Network.LocalTransition NN)
    (h : AbstractProtocol2Sum.lockstep1 codec tr = .local_ d c l') :
    ∃ (cx : X2 C1 C2) (l : Network.LocalTransition NN),
      tr = .local_ d cx l ∧ c = cx.first ∧ (l' = .interrupt ∨ l' = l) := by
  unfold AbstractProtocol2Sum.lockstep1 at h
  rcases tr with ⟨g⟩ | ⟨d', cx, l⟩
  · simp at h
  · refine ⟨cx, l, ?_⟩
    rcases l with _ | ⟨s', m', p'⟩
    · simp only [Network.Transition.local_.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, Or.inl rfl⟩
    · simp only at h
      split at h
      · simp only [Network.Transition.local_.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, Or.inr rfl⟩
      · simp only [Network.Transition.local_.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, Or.inl rfl⟩

theorem lockstep2_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (tr : Network.Transition (X2 C1 C2) NN) (d : Nat) (c : C2)
    (l' : Network.LocalTransition NN)
    (h : AbstractProtocol2Sum.lockstep2 codec tr = .local_ d c l') :
    ∃ (cx : X2 C1 C2) (l : Network.LocalTransition NN),
      tr = .local_ d cx l ∧ c = cx.second ∧ (l' = .interrupt ∨ l' = l) := by
  unfold AbstractProtocol2Sum.lockstep2 at h
  rcases tr with ⟨g⟩ | ⟨d', cx, l⟩
  · simp at h
  · refine ⟨cx, l, ?_⟩
    rcases l with _ | ⟨s', m', p'⟩
    · simp only [Network.Transition.local_.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, Or.inl rfl⟩
    · simp only at h
      split at h
      · simp only [Network.Transition.local_.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, Or.inr rfl⟩
      · simp only [Network.Transition.local_.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, Or.inl rfl⟩

theorem child1_local {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (c : PBAPI.Context)
    (l' : Network.LocalTransition Nonce)
    (h : (child1 crypto codec st tr query).base = .local_ d c l') :
    ∃ ctx l, tr.base = .local_ d ctx l ∧ (l' = .interrupt ∨ l' = l) ∧
      ((∃ x, st.nodes[d]! = some x) → ∀ q, query = some q →
        c = LBImplementation.context1 ctx) := by
  obtain ⟨cx, l, hw, hc, hl⟩ := lockstep1_local codec _ d c l' h
  obtain ⟨ctx, hb, hctx⟩ := wrapped_local crypto codec st tr query d cx l hw
  refine ⟨ctx, l, hb, hl, fun hx q hq => ?_⟩
  rw [hc, hctx hx q hq]

theorem child2_local {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (c : PBAPI.Context)
    (l' : Network.LocalTransition Nonce)
    (h : (child2 crypto codec st tr query).base = .local_ d c l') :
    ∃ ctx l, tr.base = .local_ d ctx l ∧ (l' = .interrupt ∨ l' = l) ∧
      ((∃ x, st.nodes[d]! = some x) → ∀ q, query = some q →
        c = LBImplementation.context2 q) := by
  obtain ⟨cx, l, hw, hc, hl⟩ := lockstep2_local codec _ d c l' h
  obtain ⟨ctx, hb, hctx⟩ := wrapped_local crypto codec st tr query d cx l hw
  refine ⟨ctx, l, hb, hl, fun hx q hq => ?_⟩
  rw [hc, hctx hx q hq]

theorem message_of {Nonce : Type} {l l' : Network.LocalTransition Nonce}
    {src : NodeID} {msg : Network.Message}
    {ps : List (Network.LazySignature × Nonce)}
    (hl' : l' = .message src msg ps) (hl : l' = .interrupt ∨ l' = l) :
    l = .message src msg ps := by
  rcases hl with h | h
  · rw [hl'] at h; cases h
  · rw [← h, hl']

theorem pb_nextExtra_changed {Nonce : Type} (s : AbstractPB.State)
    (t : AbstractPB.Transition PBAPI.Context Nonce)
    (h : AbstractPB.nextExtra rd s t ≠ s.extra) :
    ∃ v p d c, t.base = .local_ d c .interrupt ∧ d = s.extra.sender ∧
      AbstractPB.HonestSender s ∧ s.extra.proposal = none ∧
      c.propose () = some (v, p) ∧ AbstractPB.nextExtra rd s t =
        { s.extra with proposal := some (v, p) } := by
  rcases t with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d, c, l⟩
  · exact absurd rfl h
  · cases l with
    | interrupt =>
      simp only [AbstractPB.nextExtra, rd, AbstractPB.contextReader] at h ⊢
      cases hin : c.propose () with
      | none => rw [hin] at h; exact absurd rfl h
      | some vp =>
        rw [hin] at h
        dsimp only at h ⊢
        by_cases hg : d = s.extra.sender ∧ AbstractPB.HonestSender s ∧
            s.extra.proposal = none
        · obtain ⟨v, p⟩ := vp
          refine ⟨v, p, d, c, rfl, hg.1, hg.2.1, hg.2.2, hin, ?_⟩
          rw [ite_eq_left hg]
        · exact absurd (ite_eq_right hg) h
    | message src msg ps => exact absurd rfl h

theorem pb_nextNode_changed {Nonce : Type} (crypto : Cryptosystem Nonce)
    (s : AbstractPB.State) (t : AbstractPB.Transition PBAPI.Context Nonce)
    (i : NodeID) (x : AbstractPB.Node)
    (h : AbstractPB.nextNode rd crypto s t i x ≠ x) :
    (∃ v p c src msg ps, t.abs = .echo v p ∧
      t.base = .local_ i c (.message src msg ps) ∧ x.echoed = none ∧
      c.ev v p = true ∧ (AbstractPB.HonestSender s →
        s.extra.proposal = some (v, p)) ∧
      AbstractPB.nextNode rd crypto s t i x = { x with echoed := some (v, p) })
    ∨
    (∃ v p c l, t.abs = .certify v p ∧ t.base = .local_ i c l ∧
      x.cert = none ∧ AbstractPB.Certifiable crypto s (v, p) ∧
      (AbstractPB.HonestSender s → s.extra.proposal = some (v, p)) ∧
      AbstractPB.nextNode rd crypto s t i x = { x with cert := some (v, p) }) ∨
    (∃ c src msg ps, t.abs = .notify ∧
      t.base = .local_ i c (.message src msg ps) ∧ x.cert.isSome = true ∧
      AbstractPB.nextNode rd crypto s t i x = { x with notified := true }) := by
  rcases t with ⟨base, abs⟩
  cases abs with
  | echo v p =>
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · exact absurd rfl h
    · cases l with
      | interrupt => exact absurd rfl h
      | message src msg ps =>
        by_cases hg : d = i ∧ x.echoed = none ∧ rd.ev c v p = true ∧
            (AbstractPB.HonestSender s → s.extra.proposal = some (v, p))
        · refine Or.inl ⟨v, p, c, src, msg, ps, rfl, by rw [hg.1], hg.2.1,
            hg.2.2.1, hg.2.2.2, ?_⟩
          simp only [AbstractPB.nextNode]
          rw [ite_eq_left hg]
        · refine absurd ?_ h
          simp only [AbstractPB.nextNode]
          rw [ite_eq_right hg]
  | certify v p =>
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · exact absurd rfl h
    · by_cases hg : d = i ∧ x.cert = none ∧
          AbstractPB.Certifiable crypto s (v, p) ∧
          (AbstractPB.HonestSender s → s.extra.proposal = some (v, p))
      · refine Or.inr (Or.inl ⟨v, p, c, l, rfl, by rw [hg.1], hg.2.1, hg.2.2.1,
          hg.2.2.2, ?_⟩)
        simp only [AbstractPB.nextNode]
        rw [ite_eq_left hg]
      · refine absurd ?_ h
        simp only [AbstractPB.nextNode]
        rw [ite_eq_right hg]
  | notify =>
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · exact absurd rfl h
    · cases l with
      | interrupt => exact absurd rfl h
      | message src msg ps =>
        by_cases hg : d = i ∧ x.cert.isSome = true
        · refine Or.inr (Or.inr ⟨c, src, msg, ps, rfl, by rw [hg.1], hg.2, ?_⟩)
          simp only [AbstractPB.nextNode]
          rw [ite_eq_left hg]
        · refine absurd ?_ h
          simp only [AbstractPB.nextNode]
          rw [ite_eq_right hg]
  | noop => exact absurd rfl h
  | propose v p => exact absurd rfl h

theorem reftr_first_proposed {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (v p : ByteArray)
    (h : proposed (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st tr query) = some (v, p)) :
    (interpretTransition crypto codec st tr query).first = .propose v p := by
  simp only [interpretTransition, h]

theorem reftr_first_pos {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (hE : proposed (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st tr query) = none)
    (h : Fires crypto (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st tr query)) :
    (interpretTransition crypto codec st tr query).first = tr.abs.first := by
  simp only [interpretTransition, hE]
  exact ite_eq_left h

theorem reftr_first_neg {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (hE : proposed (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st tr query) = none)
    (h : ¬Fires crypto (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st tr query)) :
    (interpretTransition crypto codec st tr query).first = .noop := by
  simp only [interpretTransition, hE]
  exact ite_eq_right h

theorem reftr_second_pos {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (h : Fires crypto (AbstractProtocol2Sum.state2 st)
      (child2 crypto codec st tr query)) :
    (interpretTransition crypto codec st tr query).second = tr.abs.second := by
  simp only [interpretTransition]
  exact ite_eq_left h

theorem reftr_second_neg {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (h : ¬Fires crypto (AbstractProtocol2Sum.state2 st)
      (child2 crypto codec st tr query)) :
    (interpretTransition crypto codec st tr query).second = .noop := by
  simp only [interpretTransition]
  exact ite_eq_right h

def QueryFacts {Nonce : Type} (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (query : Option Query) : Prop :=
  ∀ d c l, tr.base = .local_ d c l → (∃ x, st.nodes[d]! = some x) →
    ∃ q, query = some q ∧ ∀ v p ts, q.first.verifyCert v p ts = true →
      AbstractPB.Certifiable crypto (AbstractProtocol2Sum.state1 st) (v, p)

theorem queryFacts {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (query : Option Query)
    (h : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base query) :
    QueryFacts crypto st tr query := by
  intro d c l hb ⟨x, hx⟩
  obtain ⟨hiff, hq⟩ := h
  rw [hb] at hiff hq
  have hl : d < st.nodes.length := by
    by_contra hc
    rw [getElem!_neg st.nodes d hc] at hx
    exact absurd hx (by simp)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp (hiff.mp ⟨hl, by simp [hx]⟩)
  refine ⟨q, rfl, ?_⟩
  have h1 := (hq q rfl).1
  simp only [AbstractPB.spec, AbstractPB.QueryValid] at h1
  rw [show (AbstractProtocol2Sum.state1 st).nodes = st.nodes.map
      (Option.map (·.first)) from nodes1_eq _, ifHonest_map,
    ifHonest_of_honestNode (getElem!_some hx)] at h1
  exact fun v p ts hv => ((h1.2.2.1 v p ts).1 hv).2

theorem present_of_state1 (st : State) (d : NodeID) (s : AbstractPB.Node)
    (h : HonestNode (AbstractProtocol2Sum.state1 st).nodes d s) :
    ∃ x, st.nodes[d]! = some x := by
  rw [show (AbstractProtocol2Sum.state1 st).nodes = st.nodes.map
      (Option.map (·.first)) from nodes1_eq _, honestNode_map] at h
  obtain ⟨x, hx, -⟩ := h
  exact ⟨x, honestNode_iff_getElem!.1 hx⟩

def absExtra (e : AbstractPB.ExtraState) : AbstractLB.ExtraState :=
  { sender := e.sender, proposal := e.proposal.map (·.1) }

theorem wrap_present {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : LBAPI.Context)
    (l : Network.LocalTransition Nonce) (q : Query)
    (hb : tr.base = .local_ d ctx l) (hx : ∃ x, st.nodes[d]! = some x)
    (hq : query = some q) :
    AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
        (restricted crypto codec tr query).base =
      .local_ d (JoinProgram2Sum.X2.mk (LBImplementation.context1 ctx)
        (LBImplementation.context2 q)) l := by
  obtain ⟨x, hx⟩ := hx
  have hl : d < st.nodes.length := by
    by_contra hc
    rw [getElem!_neg st.nodes _ hc] at hx
    exact absurd hx (by simp)
  rcases tr with ⟨base, abs⟩
  simp only at hb
  subst hb hq
  simp only [restricted, ProofBuilder.restrictTransition,
    AbstractProtocol2Sum.wrapTransition]
  rw [ite_eq_left ⟨hl, by simp [hx]⟩]
  rfl

theorem wrap_local {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : LBAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ d ctx l) :
    ∃ cx, AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
        (restricted crypto codec tr query).base = .local_ d cx l := by
  rcases tr with ⟨base, abs⟩
  simp only at hb
  subst hb
  simp only [restricted, ProofBuilder.restrictTransition,
    AbstractProtocol2Sum.wrapTransition]
  split_ifs <;> exact ⟨_, rfl⟩

theorem child1_base {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : LBAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ d ctx l) :
    ∃ c l', (child1 crypto codec st tr query).base = .local_ d c l' ∧
      (l' = .interrupt ∨ l' = l) := by
  obtain ⟨cx, hw⟩ := wrap_local crypto codec st tr query d ctx l hb
  show ∃ c l', AbstractProtocol2Sum.lockstep1 codec
    (AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
      (restricted crypto codec tr query).base) = _ ∧ _
  rw [hw]
  cases l with
  | interrupt => exact ⟨_, _, rfl, Or.inl rfl⟩
  | message s m p =>
    simp only [AbstractProtocol2Sum.lockstep1]
    split
    · exact ⟨_, _, rfl, Or.inr rfl⟩
    · exact ⟨_, _, rfl, Or.inl rfl⟩

theorem child2_base {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : LBAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ d ctx l) :
    ∃ c l', (child2 crypto codec st tr query).base = .local_ d c l' ∧
      (l' = .interrupt ∨ l' = l) := by
  obtain ⟨cx, hw⟩ := wrap_local crypto codec st tr query d ctx l hb
  show ∃ c l', AbstractProtocol2Sum.lockstep2 codec
    (AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
      (restricted crypto codec tr query).base) = _ ∧ _
  rw [hw]
  cases l with
  | interrupt => exact ⟨_, _, rfl, Or.inl rfl⟩
  | message s m p =>
    simp only [AbstractProtocol2Sum.lockstep2]
    split
    · exact ⟨_, _, rfl, Or.inr rfl⟩
    · exact ⟨_, _, rfl, Or.inl rfl⟩

theorem child1_present {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : LBAPI.Context)
    (l : Network.LocalTransition Nonce) (q : Query)
    (hb : tr.base = .local_ d ctx l) (hx : ∃ x, st.nodes[d]! = some x)
    (hq : query = some q) : ∃ l', (child1 crypto codec st tr query).base =
        .local_ d (LBImplementation.context1 ctx) l' ∧
      (l' = .interrupt ∨ l' = l) := by
  have hw := wrap_present crypto codec st tr query d ctx l q hb hx hq
  show ∃ l', AbstractProtocol2Sum.lockstep1 codec
    (AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
      (restricted crypto codec tr query).base) = _ ∧ _
  rw [hw]
  cases l with
  | interrupt => exact ⟨_, rfl, Or.inl rfl⟩
  | message s m p =>
    simp only [AbstractProtocol2Sum.lockstep1]
    split
    · exact ⟨_, rfl, Or.inr rfl⟩
    · exact ⟨_, rfl, Or.inl rfl⟩

theorem child2_present {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : LBAPI.Context)
    (l : Network.LocalTransition Nonce) (q : Query)
    (hb : tr.base = .local_ d ctx l) (hx : ∃ x, st.nodes[d]! = some x)
    (hq : query = some q) : ∃ l', (child2 crypto codec st tr query).base =
        .local_ d (LBImplementation.context2 q) l' ∧
      (l' = .interrupt ∨ l' = l) := by
  have hw := wrap_present crypto codec st tr query d ctx l q hb hx hq
  show ∃ l', AbstractProtocol2Sum.lockstep2 codec
    (AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
      (restricted crypto codec tr query).base) = _ ∧ _
  rw [hw]
  cases l with
  | interrupt => exact ⟨_, rfl, Or.inl rfl⟩
  | message s m p =>
    simp only [AbstractProtocol2Sum.lockstep2]
    split
    · exact ⟨_, rfl, Or.inr rfl⟩
    · exact ⟨_, rfl, Or.inl rfl⟩

theorem fires_abs {Nonce : Type} (crypto : Cryptosystem Nonce)
    (s : AbstractPB.State) (t : AbstractPB.Transition PBAPI.Context Nonce)
    (h : Fires crypto s t) : t.abs ≠ .noop ∧ ∀ v p, t.abs ≠ .propose v p := by
  obtain ⟨i, x, -, hch⟩ := h
  rcases pb_nextNode_changed crypto s t i x hch with
    ⟨_, _, _, _, _, _, ha, -⟩ | ⟨_, _, _, _, ha, -⟩ | ⟨_, _, _, _, ha, -⟩ <;>
  · rw [ha]; exact ⟨by simp, fun _ _ => by simp⟩

theorem proposed_some {Nonce : Type} (s : AbstractPB.State)
    (t : AbstractPB.Transition PBAPI.Context Nonce) (v p : ByteArray)
    (h : proposed s t = some (v, p)) :
    ∃ d c, t.base = .local_ d c .interrupt ∧ d = s.extra.sender ∧
      AbstractPB.HonestSender s ∧ s.extra.proposal = none ∧
      c.propose () = some (v, p) ∧ AbstractPB.nextExtra rd s t =
        { s.extra with proposal := some (v, p) } := by
  unfold proposed at h
  split_ifs at h with hne
  obtain ⟨v', p', d, c, hb, hd, hs, hp, hc, he⟩ := pb_nextExtra_changed s t hne
  rw [he] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨d, c, hb, hd, hs, hp, hc, he⟩

theorem proposed_none {Nonce : Type} (s : AbstractPB.State)
    (t : AbstractPB.Transition PBAPI.Context Nonce)
    (h : proposed s t = none) : AbstractPB.nextExtra rd s t = s.extra := by
  by_contra hne
  obtain ⟨v, p, -, -, -, -, -, -, -, he⟩ := pb_nextExtra_changed s t hne
  unfold proposed at h
  rw [ite_eq_left hne, he] at h
  cases h

theorem proposed_message {Nonce : Type} (s : AbstractPB.State)
    (t : AbstractPB.Transition PBAPI.Context Nonce) (d : NodeID)
    (c : PBAPI.Context) (src : NodeID) (msg : Network.Message)
    (ps : List (Network.LazySignature × Nonce))
    (hb : t.base = .local_ d c (.message src msg ps)) :
      proposed s t = none := by
  cases hP : proposed s t with
  | none => rfl
  | some vp =>
    obtain ⟨v, p⟩ := vp
    obtain ⟨_, _, hb', -⟩ := proposed_some s t v p hP
    rw [hb] at hb'
    cases hb'

theorem reftr_first_echo {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (v p : ByteArray)
    (h : (interpretTransition crypto codec st tr query).first = .echo v p) :
    Fires crypto (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st tr query) ∧ tr.abs.first = .echo v p := by
  cases hP : proposed (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st tr query) with
  | some vp =>
    obtain ⟨v', p'⟩ := vp
    rw [reftr_first_proposed crypto codec st tr query v' p' hP] at h
    cases h
  | none =>
    by_cases hF : Fires crypto (AbstractProtocol2Sum.state1 st)
        (child1 crypto codec st tr query)
    · rw [reftr_first_pos crypto codec st tr query hP hF] at h
      exact ⟨hF, h⟩
    · rw [reftr_first_neg crypto codec st tr query hP hF] at h
      cases h

theorem extra_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (hq : QueryFacts crypto st tr query) :
    absExtra (AbstractPB.nextExtra rd (AbstractProtocol2Sum.state1 st)
        (child1 crypto codec st tr query)) =
      AbstractLB.nextExtra (interp codec st)
        { base := tr.base,
          abs := interpretTransition crypto codec st tr query } := by
  rcases tr with ⟨base, abs⟩
  cases hP : proposed (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st ⟨base, abs⟩ query) with
  | some vp =>
    obtain ⟨v, p⟩ := vp
    have hfirst := reftr_first_proposed crypto codec st ⟨base, abs⟩ query v p hP
    obtain ⟨d, c, hb, hd, hs, hp0, hc, he⟩ := proposed_some _ _ v p hP
    obtain ⟨ctx, l, htb, -, hctx⟩ :=
      child1_local crypto codec st ⟨base, abs⟩ query d c .interrupt hb
    have hpres : ∃ x, st.nodes[d]! = some x := by
      obtain ⟨s, hsn⟩ := hs
      rw [hd]
      exact present_of_state1 st _ s hsn
    obtain ⟨q, hq', -⟩ := hq d ctx l htb hpres
    have hc1 := hctx hpres q hq'
    subst hc1
    simp only [LBImplementation.context1, Option.map_eq_some_iff,
      Prod.mk.injEq] at hc
    obtain ⟨v', hv', rfl, rfl⟩ := hc
    rw [he]
    simp only at htb
    subst htb
    have hs' : AbstractLB.HonestSender (interp codec st) :=
      (honestSender_iff codec st).2 hs
    have hp' : (interp codec st).extra.proposal = none := by
      show (AbstractProtocol2Sum.state1 st).extra.proposal.map _ = none
      rw [hp0]
      rfl
    cases l with
    | interrupt =>
      simp only [AbstractLB.nextExtra, hv']
      rw [ite_eq_left ⟨hd, hs', hp'⟩]
      rfl
    | message src msg ps =>
      simp only [AbstractLB.nextExtra, hfirst]
      rw [ite_eq_left ⟨hd, hp', fun _ => hv'⟩]
      rfl
  | none =>
    have hE := proposed_none _ _ hP
    rw [hE]
    symm
    rcases base with ⟨g⟩ | ⟨d, ctx, l⟩
    · rfl
    · cases l with
      | interrupt =>
        simp only [AbstractLB.nextExtra]
        cases hcp : ctx.propose () with
        | none => rfl
        | some v =>
          simp only
          rw [ite_eq_right]
          · rfl
          rintro ⟨hd, hs, hp0⟩
          obtain ⟨s, hsn⟩ := (honestSender_iff codec st).1 hs
          have hpres : ∃ x, st.nodes[d]! = some x := by
            rw [hd]
            exact present_of_state1 st _ s hsn
          obtain ⟨q, hq', -⟩ := hq d ctx .interrupt rfl hpres
          obtain ⟨l', hcb, hl'⟩ := child1_present crypto codec st
            ⟨.local_ d ctx .interrupt, abs⟩ query d ctx .interrupt q rfl hpres
            hq'
          have hl'' : l' = .interrupt := by rcases hl' with h | h <;> exact h
          subst hl''
          have hp1 : (AbstractProtocol2Sum.state1 st).extra.proposal = none :=
            Option.map_eq_none_iff.mp hp0
          unfold AbstractPB.nextExtra at hE
          rw [hcb] at hE
          simp only [rd, AbstractPB.contextReader, LBImplementation.context1,
            hcp, Option.map_some] at hE
          rw [ite_eq_left ⟨hd, ⟨s, hsn⟩, hp1⟩] at hE
          have h1 := congrArg AbstractPB.ExtraState.proposal hE
          rw [hp1] at h1
          cases h1
      | message src msg ps =>
        simp only [AbstractLB.nextExtra]
        by_cases hF : Fires crypto (AbstractProtocol2Sum.state1 st)
            (child1 crypto codec st ⟨.local_ d ctx (.message src msg ps), abs⟩
              query)
        · rw [reftr_first_pos crypto codec st _ query hP hF]
          have hnp := (fires_abs crypto _ _ hF).2
          cases ha : abs.first with
          | propose v p => exact absurd ha (hnp v p)
          | _ => rfl
        · rw [reftr_first_neg crypto codec st _ query hP hF]
          rfl

theorem fires1_node {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (id : NodeID) (n : CSig.Node)
    (hn : st.nodes[id]! = some n)
    (hF : Fires crypto (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st tr query)) (c : LBAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ id c l) :
    AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st tr query) id n.first ≠ n.first := by
  obtain ⟨i, x, hx, hch⟩ := hF
  have hi : i = id := by
    rcases pb_nextNode_changed crypto _ _ i x hch with
      ⟨_, _, _, _, _, _, -, hb', -⟩ | ⟨_, _, _, _, -, hb', -⟩ |
      ⟨_, _, _, _, -, hb', -⟩ <;>
    · obtain ⟨_, _, htb', -, -⟩ :=
        child1_local crypto codec st tr query _ _ _ hb'
      rw [hb] at htb'
      exact (Network.Transition.local_.inj htb').1.symm
  subst hi
  rw [state1_getElem! st i n hn] at hx
  cases hx
  exact hch

theorem fires2_node {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (id : NodeID) (n : CSig.Node)
    (hn : st.nodes[id]! = some n)
    (hF : Fires crypto (AbstractProtocol2Sum.state2 st)
      (child2 crypto codec st tr query)) (c : LBAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ id c l) :
    AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state2 st)
      (child2 crypto codec st tr query) id n.second ≠ n.second := by
  obtain ⟨i, x, hx, hch⟩ := hF
  have hi : i = id := by
    rcases pb_nextNode_changed crypto _ _ i x hch with
      ⟨_, _, _, _, _, _, -, hb', -⟩ | ⟨_, _, _, _, -, hb', -⟩ |
      ⟨_, _, _, _, -, hb', -⟩ <;>
    · obtain ⟨_, _, htb', -, -⟩ :=
        child2_local crypto codec st tr query _ _ _ hb'
      rw [hb] at htb'
      exact (Network.Transition.local_.inj htb').1.symm
  subst hi
  rw [state2_getElem! st i n hn] at hx
  cases hx
  exact hch

theorem node1_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (id : NodeID) (n : CSig.Node)
    (hn : st.nodes[id]! = some n) : AbstractLB.nextNode1 (interp codec st)
        { base := tr.base,
          abs := interpretTransition crypto codec st tr query } id
        (absNode n) =
      { absNode n with
        echoed1 :=
          (AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state1 st)
          (child1 crypto codec st tr query) id n.first).echoed } := by
  by_cases hch : (AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st tr query) id n.first).echoed = n.first.echoed
  · rw [hch]
    show _ = absNode n
    unfold AbstractLB.nextNode1
    split
    · next v p hfirst =>
      split
      · next dest ctx src msg ps htb =>
        rw [ite_eq_right]
        rintro ⟨rfl, -, -⟩
        obtain ⟨hF, habs⟩ :=
          reftr_first_echo crypto codec st tr query v p hfirst
        have hne := fires1_node crypto codec st tr query dest n hn hF ctx _ htb
        rcases pb_nextNode_changed crypto _ _ dest n.first hne with
          ⟨v', p', -, -, -, -, -, -, hnone, -, -, he⟩ |
          ⟨_, _, _, _, ha, -⟩ | ⟨_, _, _, _, ha, -⟩
        · rw [he, hnone] at hch
          cases hch
        · cases ha.symm.trans habs
        · cases ha.symm.trans habs
      · rfl
    · rfl
  · have hne : AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state1 st)
        (child1 crypto codec st tr query) id n.first ≠ n.first :=
      fun h => hch (by rw [h])
    rcases pb_nextNode_changed crypto _ _ id n.first hne with
      ⟨v, p, c, src, msg, ps, habs, hb, hnone, -, hhs, he⟩ |
      ⟨_, _, _, _, -, -, -, -, -, he⟩ | ⟨_, _, _, _, -, -, -, he⟩
    · have hF : Fires crypto (AbstractProtocol2Sum.state1 st)
          (child1 crypto codec st tr query) :=
        ⟨id, n.first, state1_getElem! st id n hn, hne⟩
      have hP :=
        proposed_message (AbstractProtocol2Sum.state1 st) _ id c src msg ps hb
      have hfirst : (interpretTransition crypto codec st tr query).first =
          .echo v p := by
        rw [reftr_first_pos crypto codec st tr query hP hF]
        exact habs
      obtain ⟨ctx, l, htb, hl, -⟩ :=
        child1_local crypto codec st tr query id c _ hb
      have hl' := message_of rfl hl
      subst hl'
      rw [he]
      simp only [AbstractLB.nextNode1, hfirst, htb]
      rw [ite_eq_left]
      refine ⟨trivial, hnone, fun hs => ?_⟩
      have hp := hhs ((honestSender_iff codec st).1 hs)
      show (AbstractProtocol2Sum.state1 st).extra.proposal.map _ = _
      rw [hp]
      rfl
    · exact absurd (by rw [he]) hch
    · exact absurd (by rw [he]) hch

theorem node2_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (hq : QueryFacts crypto st tr query) (id : NodeID)
    (n : CSig.Node) (hn : st.nodes[id]! = some n) (x : AbstractLB.Node)
    (hxl : x.locked = n.second.echoed) (hxc : x.cert = n.second.cert) :
    AbstractLB.nextNode2 crypto (interp codec st)
        { base := tr.base,
          abs := interpretTransition crypto codec st tr query } id x =
      { x with
        locked :=
          (AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state2 st)
          (child2 crypto codec st tr query) id n.second).echoed,
        cert := (AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state2 st)
          (child2 crypto codec st tr query) id n.second).cert } := by
  by_cases hF : Fires crypto (AbstractProtocol2Sum.state2 st)
      (child2 crypto codec st tr query)
  swap
  · have hN : AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state2 st)
        (child2 crypto codec st tr query) id n.second = n.second := by
      by_contra hne
      exact hF ⟨id, n.second, state2_getElem! st id n hn, hne⟩
    rw [hN, ← hxl, ← hxc]
    simp only [AbstractLB.nextNode2, reftr_second_neg crypto codec
        st tr query hF]
  have hsec := reftr_second_pos crypto codec st tr query hF
  by_cases hN : AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state2 st)
      (child2 crypto codec st tr query) id n.second = n.second
  · rw [hN, ← hxl, ← hxc]
    obtain ⟨i, y, hy, hch⟩ := hF
    have hi : i ≠ id := by
      rintro rfl
      rw [state2_getElem! st i n hn] at hy
      cases hy
      exact hch hN
    rcases pb_nextNode_changed crypto _ _ i y hch with
      ⟨v, ts, c, src, msg, ps, habs, hb, -⟩ | ⟨v, ts, c, l, habs, hb, -⟩ |
      ⟨c, src, msg, ps, habs, hb, -⟩
    · have habs' : tr.abs.second = .echo v ts := habs
      obtain ⟨ctx, l, htb, hl, -⟩ :=
        child2_local crypto codec st tr query i c _ hb
      have hl' := message_of rfl hl
      subst hl'
      simp only [AbstractLB.nextNode2, hsec, habs', htb]
      rw [ite_eq_right]
      exact fun h => hi h.1
    · have habs' : tr.abs.second = .certify v ts := habs
      obtain ⟨ctx, l', htb, -, -⟩ :=
        child2_local crypto codec st tr query i c _ hb
      simp only [AbstractLB.nextNode2, hsec, habs', htb]
      rw [ite_eq_right]
      exact fun h => hi h.1
    · have habs' : tr.abs.second = .notify := habs
      simp only [AbstractLB.nextNode2, hsec, habs']
  · rcases pb_nextNode_changed crypto _ _ id n.second hN with
      ⟨v, ts, c, src, msg, ps, habs, hb, hnone, hev, -, he⟩ |
      ⟨v, ts, c, l, habs, hb, hnone, hcert, -, he⟩ |
      ⟨c, src, msg, ps, habs, hb, -, he⟩
    · have habs' : tr.abs.second = .echo v ts := habs
      obtain ⟨ctx, l, htb, hl, hctx⟩ :=
        child2_local crypto codec st tr query id c _ hb
      have hl' := message_of rfl hl
      subst hl'
      obtain ⟨q, hq', hver⟩ := hq id ctx _ htb ⟨n, hn⟩
      have hc := hctx ⟨n, hn⟩ q hq'
      subst hc
      have hlock : AbstractLB.Lockable crypto (interp codec st)
          (v, ByteArray.empty) :=
        (lockable_iff crypto codec st _).1 (hver v ByteArray.empty ts hev)
      rw [he]
      simp only [AbstractLB.nextNode2, hsec, habs', htb]
      rw [ite_eq_left ⟨trivial, by rw [hxl]; exact hnone, hlock⟩]
      obtain ⟨e1, lk, ct⟩ := x
      simp only at hxc
      subst hxc
      rfl
    · have habs' : tr.abs.second = .certify v ts := habs
      obtain ⟨ctx, l', htb, -, -⟩ :=
        child2_local crypto codec st tr query id c _ hb
      have hdel : AbstractLB.Deliverable crypto (interp codec st) (v, ts) :=
        (deliverable_iff crypto codec st _).1 hcert
      rw [he]
      simp only [AbstractLB.nextNode2, hsec, habs', htb]
      rw [ite_eq_left ⟨trivial, by rw [hxc]; exact hnone, hdel⟩]
      obtain ⟨e1, lk, ct⟩ := x
      simp only at hxl
      subst hxl
      rfl
    · have habs' : tr.abs.second = .notify := habs
      rw [he]
      simp only [AbstractLB.nextNode2, hsec, habs']
      rw [← hxl, ← hxc]

theorem next_local {E T N C Nonce : Type}
    (f : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      E)
    (g : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      NodeID → N → N) (s : ProofBuilder.AbstractState E N)
    (t : AbstractNetwork.Transition C Nonce T) (d : NodeID) (c : C)
    (l : Network.LocalTransition Nonce) (h : t.base = .local_ d c l) :
    ProofBuilder.next f g s t =
      { extra := f s t, nodes := ProofBuilder.nextNodes g s t } := by
  rcases t with ⟨base, abs⟩
  simp only at h
  subst h
  rfl

theorem nextNodes_getElem? {E T N C Nonce : Type}
    (g : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      NodeID → N → N) (s : ProofBuilder.AbstractState E N)
    (t : AbstractNetwork.Transition C Nonce T) (i : Nat) :
    (ProofBuilder.nextNodes g s t)[i]? = s.nodes[i]?.map (Option.map (g s t i))
    := by
  by_cases hi : i < s.nodes.length
  · rw [List.getElem?_eq_getElem (by simpa [ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_getElem hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Option.map_some]
    split <;> simp_all
  · rw [List.getElem?_eq_none (by simpa [ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_none (by simpa using hi)]
    rfl

theorem pb_next_extra {Nonce : Type} (crypto : Cryptosystem Nonce)
    (s : AbstractPB.State) (t : AbstractPB.Transition PBAPI.Context Nonce) :
    (AbstractPB.next rd crypto s t).extra = AbstractPB.nextExtra rd s t := by
  rcases t with ⟨⟨g⟩ | ⟨d, c, l⟩, abs⟩
  · cases g
    rfl
  · rfl

theorem pb_honestSender_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (s : AbstractPB.State) (t : AbstractPB.Transition PBAPI.Context Nonce) :
    AbstractPB.HonestSender (AbstractPB.next rd crypto s t) ↔
      AbstractPB.HonestSender s := by
  unfold AbstractPB.HonestSender
  rw [AbstractPB.next_sender]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨n0, hn0, -⟩ := AbstractPB.honestNode_next rd crypto s t _ x hx
    exact ⟨n0, hn0⟩
  · rintro ⟨n0, hn0⟩
    rcases AbstractPB.honestNode_next_of rd crypto s t _ n0 hn0 with h | h
    · exact ⟨_, h⟩
    · exact ⟨n0, by rw [h]; exact hn0⟩

noncomputable abbrev cnext {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (qy : Option Query) : State :=
  ProofBuilder.next ((cvx (Nonce := Nonce)).extra' crypto codec pc)
    ((cvx (Nonce := Nonce)).node' crypto codec pc) st
    (restricted crypto codec tr qy)

theorem cnext_state1 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    AbstractProtocol2Sum.state1 (cnext crypto codec pc st tr qy) =
      AbstractPB.next rd crypto (AbstractProtocol2Sum.state1 st)
        (child1 crypto codec st tr qy) := by
  rcases tr with ⟨⟨g⟩ | ⟨d, ctx, l⟩, abs⟩
  · cases g
    rfl
  · obtain ⟨c, l', hcb, -⟩ :=
      child1_base crypto codec st ⟨.local_ d ctx l, abs⟩ qy d ctx l rfl
    unfold cnext AbstractPB.next
    rw [next_local _ _ _ _ d _ l rfl, next_local _ _ _ _ d c l' hcb]
    simp only [AbstractProtocol2Sum.state1, ProofBuilder.AbstractState.mk.injEq]
    refine ⟨rfl, ?_⟩
    apply List.ext_getElem?
    intro i
    rw [nodes1_getElem?, nextNodes_getElem?, nextNodes_getElem?,
      nodes1_getElem?]
    cases st.nodes[i]? with
    | none => rfl
    | some o => cases o <;> rfl

theorem cnext_state2 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    AbstractProtocol2Sum.state2 (cnext crypto codec pc st tr qy) =
      AbstractPB.next rd crypto (AbstractProtocol2Sum.state2 st)
        (child2 crypto codec st tr qy) := by
  rcases tr with ⟨⟨g⟩ | ⟨d, ctx, l⟩, abs⟩
  · cases g
    rfl
  · obtain ⟨c, l', hcb, -⟩ :=
      child2_base crypto codec st ⟨.local_ d ctx l, abs⟩ qy d ctx l rfl
    unfold cnext AbstractPB.next
    rw [next_local _ _ _ _ d _ l rfl, next_local _ _ _ _ d c l' hcb]
    simp only [AbstractProtocol2Sum.state2, ProofBuilder.AbstractState.mk.injEq]
    refine ⟨rfl, ?_⟩
    apply List.ext_getElem?
    intro i
    rw [nodes2_getElem?, nextNodes_getElem?, nextNodes_getElem?,
      nodes2_getElem?]
    cases st.nodes[i]? with
    | none => rfl
    | some o => cases o <;> rfl

noncomputable def stepNode {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (i : NodeID) (n : CSig.Node) : CSig.Node :=
  JoinProgram2Sum.X2.mk
    (AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st tr qy) i n.first)
    (AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state2 st)
      (child2 crypto codec st tr qy) i n.second)

theorem cnext_getElem? {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (qy : Option Query) (i : Nat) :
    (cnext crypto codec pc st tr qy).nodes[i]? =
      st.nodes[i]?.map (Option.map (stepNode crypto codec st tr qy i)) := by
  rcases tr with ⟨⟨g⟩ | ⟨d, ctx, l⟩, abs⟩
  · cases g
    have h : ∀ n, stepNode crypto codec st ⟨.global .noop, abs⟩ qy i n = n :=
      fun n => by
        have e1 : AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state1 st)
            (child1 crypto codec st ⟨.global .noop, abs⟩ qy) i n.first =
              n.first :=
          AbstractPB.nextNode_global rd crypto _ .noop abs.first i n.first
        have e2 : AbstractPB.nextNode rd crypto (AbstractProtocol2Sum.state2 st)
            (child2 crypto codec st ⟨.global .noop, abs⟩ qy) i n.second =
              n.second :=
          AbstractPB.nextNode_global rd crypto _ .noop abs.second i n.second
        unfold stepNode
        rw [e1, e2]
    show st.nodes[i]? = _
    cases st.nodes[i]? with
    | none => rfl
    | some o => cases o <;> simp [h]
  · unfold cnext
    rw [next_local _ _ _ _ d _ l rfl, nextNodes_getElem?]
    rfl

theorem cnext_honestNode {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (qy : Option Query) (i : NodeID) (x : CSig.Node)
    (h : HonestNode (cnext crypto codec pc st tr qy).nodes i x) :
    ∃ x0, HonestNode st.nodes i x0 ∧ x = stepNode crypto codec st tr qy i x0
    := by
  unfold HonestNode at h ⊢
  rw [cnext_getElem?] at h
  cases ho : st.nodes[i]? with
  | none => simp [ho] at h
  | some o =>
    cases o with
    | none => simp [ho] at h
    | some x0 =>
      simp only [ho, Option.map_some, Option.some.injEq] at h
      exact ⟨x0, rfl, h.symm⟩

theorem cnext_honestNode_of {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (qy : Option Query) (i : NodeID) (x : CSig.Node)
    (h : HonestNode st.nodes i x) :
    HonestNode (cnext crypto codec pc st tr qy).nodes i
      (stepNode crypto codec st tr qy i x) := by
  unfold HonestNode at h ⊢
  rw [cnext_getElem?, h]
  rfl

theorem cnext_sender1 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    (cnext crypto codec pc st tr qy).extra.first.sender =
      st.extra.first.sender := by
  have h := congrArg (fun s => s.extra.sender)
    (cnext_state1 crypto codec pc st tr qy)
  simp only at h
  rw [AbstractPB.next_sender] at h
  exact h

theorem cnext_sender2 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    (cnext crypto codec pc st tr qy).extra.second.sender =
      st.extra.second.sender := by
  have h := congrArg (fun s => s.extra.sender)
    (cnext_state2 crypto codec pc st tr qy)
  simp only at h
  rw [AbstractPB.next_sender] at h
  exact h

theorem cnext_proposal1 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    (cnext crypto codec pc st tr qy).extra.first =
      AbstractPB.nextExtra rd (AbstractProtocol2Sum.state1 st)
        (child1 crypto codec st tr qy) := by
  have h := congrArg (fun s => s.extra) (cnext_state1 crypto codec pc st tr qy)
  simp only at h
  rw [pb_next_extra] at h
  exact h

theorem cnext_proposal2 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    (cnext crypto codec pc st tr qy).extra.second =
      AbstractPB.nextExtra rd (AbstractProtocol2Sum.state2 st)
        (child2 crypto codec st tr qy) := by
  have h := congrArg (fun s => s.extra) (cnext_state2 crypto codec pc st tr qy)
  simp only at h
  rw [pb_next_extra] at h
  exact h

theorem honestNode_first (st : State) (i : NodeID) (x : CSig.Node)
    (h : HonestNode st.nodes i x) :
    HonestNode (AbstractProtocol2Sum.state1 st).nodes i x.first := by
  rw [show (AbstractProtocol2Sum.state1 st).nodes = st.nodes.map
      (Option.map (·.first)) from nodes1_eq _, honestNode_map]
  exact ⟨x, h, rfl⟩

theorem honestNode_second (st : State) (i : NodeID) (x : CSig.Node)
    (h : HonestNode st.nodes i x) :
    HonestNode (AbstractProtocol2Sum.state2 st).nodes i x.second := by
  rw [show (AbstractProtocol2Sum.state2 st).nodes = st.nodes.map
      (Option.map (·.second)) from nodes2_eq _, honestNode_map]
  exact ⟨x, h, rfl⟩

theorem present_of_state2 (st : State) (d : NodeID) (s : AbstractPB.Node)
    (h : HonestNode (AbstractProtocol2Sum.state2 st).nodes d s) :
    ∃ x, st.nodes[d]! = some x := by
  rw [show (AbstractProtocol2Sum.state2 st).nodes = st.nodes.map
      (Option.map (·.second)) from nodes2_eq _, honestNode_map] at h
  obtain ⟨x, hx, -⟩ := h
  exact ⟨x, honestNode_iff_getElem!.1 hx⟩

theorem query_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (query : Option Query) (d : NodeID)
    (c : LBAPI.Context) (l : Network.LocalTransition Nonce) (x : CSig.Node)
    (h : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base query)
    (hb : tr.base = .local_ d c l) (hx : st.nodes[d]! = some x) :
    ∃ q, query = some q ∧ (∀ v p ts, q.first.cert () = some (v, p, ts) →
        x.first.cert = some (v, p) ∧ q.first.verifyCert v p ts = true) ∧
      (∀ v p ts, q.first.verifyCert v p ts = true ↔
        (ts = crypto.combined ((AbstractProtocol2Sum.codec1 codec).enc
            (propose v p)) ∧
          AbstractPB.Certifiable crypto (AbstractProtocol2Sum.state1 st)
            (v, p))) ∧
      (∀ v p, x.first.cert = some (v, p) →
        ∃ ts, q.first.cert () = some (v, p, ts)) := by
  obtain ⟨hiff, hq⟩ := h
  rw [hb] at hiff hq
  have hl : d < st.nodes.length := by
    by_contra hc
    rw [getElem!_neg st.nodes d hc] at hx
    exact absurd hx (by simp)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp (hiff.mp ⟨hl, by simp [hx]⟩)
  refine ⟨q, rfl, ?_⟩
  have h1 := (hq q rfl).1
  simp only [AbstractPB.spec, AbstractPB.QueryValid] at h1
  rw [show (AbstractProtocol2Sum.state1 st).nodes = st.nodes.map
      (Option.map (·.first)) from nodes1_eq _, ifHonest_map,
    ifHonest_of_honestNode (getElem!_some hx)] at h1
  exact h1.2

theorem honestSender_12 (st : State) (h3 : ∀ i x, HonestNode st.nodes i x →
      st.extra.second.sender = st.extra.first.sender)
    (h : AbstractPB.HonestSender (AbstractProtocol2Sum.state2 st)) :
    AbstractPB.HonestSender (AbstractProtocol2Sum.state1 st) := by
  obtain ⟨s2, hs2⟩ := h
  obtain ⟨x, hx⟩ := present_of_state2 st _ s2 hs2
  have hx' := getElem!_some hx
  have he := h3 _ x hx'
  refine ⟨x.first, ?_⟩
  have := honestNode_first st _ x hx'
  rw [show (AbstractProtocol2Sum.state2 st).extra.sender =
    st.extra.second.sender from rfl, he] at this
  exact this

theorem child2_of_child1_message {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (c : PBAPI.Context) (src : NodeID)
    (msg : Network.Message) (ps : List (Network.LazySignature × Nonce))
    (hb : (child1 crypto codec st tr query).base =
      .local_ d c (.message src msg ps)) :
    ∃ c2, (child2 crypto codec st tr query).base = .local_ d c2 .interrupt := by
  obtain ⟨ctx, l, htb, hl, -⟩ := child1_local crypto codec st tr query d c _ hb
  have hl' := message_of rfl hl
  subst hl'
  obtain ⟨cx, hw⟩ := wrap_local crypto codec st tr query d ctx _ htb
  have h1 : AbstractProtocol2Sum.lockstep1 codec
      (.local_ d cx (.message src msg ps)) =
        .local_ d c (.message src msg ps) := by
    rw [← hw]
    exact hb
  show ∃ c2, AbstractProtocol2Sum.lockstep2 codec
    (AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
      (restricted crypto codec tr query).base) = _
  rw [hw]
  simp only [AbstractProtocol2Sum.lockstep1] at h1
  simp only [AbstractProtocol2Sum.lockstep2]
  cases hdec : codec.dec msg with
  | none =>
    rw [hdec] at h1
    cases h1
  | some u =>
    cases u with
    | first m => exact ⟨_, rfl⟩
    | second m =>
      rw [hdec] at h1
      cases h1

theorem pb_sender_cert {Nonce : Type} (crypto : Cryptosystem Nonce)
    (s : AbstractPB.State) (t : AbstractPB.Transition PBAPI.Context Nonce)
    (x : AbstractPB.Node) (vp : AbstractPB.Value)
    (hs : HonestNode s.nodes s.extra.sender x) (hx : x.cert = none)
    (h : (AbstractPB.nextNode rd crypto s t s.extra.sender x).cert = some vp) :
    s.extra.proposal = some vp := by
  have hne : AbstractPB.nextNode rd crypto s t s.extra.sender x ≠ x := by
    intro he; rw [he, hx] at h; cases h
  rcases pb_nextNode_changed crypto s t _ x hne with
    ⟨_, _, _, _, _, _, -, -, -, -, -, he⟩ |
    ⟨v, p, _, _, -, -, -, -, hprop, he⟩ | ⟨_, _, _, _, -, -, -, he⟩
  · rw [he] at h; simp only at h; rw [hx] at h; cases h
  · rw [he] at h
    simp only [Option.some.injEq] at h
    rw [← h]
    exact hprop ⟨x, hs⟩
  · rw [he] at h; simp only at h; rw [hx] at h; cases h

theorem computeParams0_mapParams (params : List (Option LBAPI.Parameters)) :
    JoinNetwork2.computeParams0
        (ProofBuilder.mapParams LBImplementation.pp params) =
      params.map (Option.map LBImplementation.pbParameters) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams0, ProofBuilder.mapParams]
  · intro i h1 h2
    simp only [JoinNetwork2.computeParams0, ProofBuilder.mapParams,
      Dafny.Seq.getElem_gen, List.getElem_map, Fin.getElem_fin]
    have hi : i < params.length := by simpa using h2
    cases params[i]'hi <;> rfl

theorem computeParams1_mapParams (params : List (Option LBAPI.Parameters)) :
    JoinNetwork2.computeParams1
        (ProofBuilder.mapParams LBImplementation.pp params) =
      params.map (Option.map LBImplementation.pbParameters) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams1, ProofBuilder.mapParams]
  · intro i h1 h2
    simp only [JoinNetwork2.computeParams1, ProofBuilder.mapParams,
      Dafny.Seq.getElem_gen, List.getElem_map, Fin.getElem_fin]
    have hi : i < params.length := by simpa using h2
    cases params[i]'hi <;> rfl

theorem param_refinement (params : List (Option LBAPI.Parameters))
    (h : ProofBuilder.Params.Agree LBAPI.Parameters.sender params) :
    ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.Params.Agree PBAPI.Parameters.sender)
      (ProofBuilder.Params.Agree PBAPI.Parameters.sender)
      (ProofBuilder.mapParams LBImplementation.pp params) := by
  obtain ⟨pub, hpub⟩ := h
  refine ⟨⟨pub, fun i p hp => ?_⟩, ⟨pub, fun i p hp => ?_⟩⟩
  · rw [computeParams0_mapParams, honestNode_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hpub i q hq
  · rw [computeParams1_mapParams, honestNode_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hpub i q hq

theorem side_conditions {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) :
    let vx := cvx (Nonce := Nonce)
    let avx := AbstractLB.spec (PC := AbstractLB.PrivateCall)
      (Message := Message) (Nonce := Nonce)
    ProofBuilder.QueryContextCompatible codec fn vx.Eqvqy vx.Eqvctx ∧
    ProofBuilder.QueryEquivalencePreserved codec vx.Eqvqy avx.Eqvqy
      (LBImplementation.interface (M := Message)) ∧
    ProofBuilder.ContextEquivalencePreserved codec fn vx.Eqvqy vx.Eqvctx
      avx.Eqvctx ∧
    ProofBuilder.QueryValidCompatible avx.Eqvqy (avx.Qyp crypto codec {}) := by
  refine ⟨?_, ?_, ?_, ProofBuilder.queryValidCompatible_eq _⟩
  · intro evt ctx q q' h
    have h1 : q.first = q'.first := h.1
    refine ⟨rfl, ?_⟩
    show LBImplementation.context2 q = LBImplementation.context2 q'
    simp only [LBImplementation.context2, h1]
  · intro evt q q' h
    have : q = q' := by
      obtain ⟨h1, h2⟩ := h
      cases q
      cases q'
      simp only [JoinProgram2Sum.X2.mk.injEq]
      exact ⟨h1, h2⟩
    subst this
    rfl
  · intro evt q ctx ctx' h
    have h' : ctx = ctx' := h.2
    subst h'
    exact ⟨rfl, rfl⟩

theorem state_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : X2 AbstractPB.PrivateCall
      AbstractPB.PrivateCall)
    (params : List (Option LBAPI.Parameters)) (st : State) :
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      interpretExtra interpretNode Invar
      (ProofBuilder.InitAt (ProofBuilder.mapParams LBImplementation.pp params)
        ((cvx (Nonce := Nonce)).Init pc
          (ProofBuilder.mapParams LBImplementation.pp params)))
      (ProofBuilder.PublicInit params
        ((AbstractLB.spec (PC := AbstractLB.PrivateCall) (Message := Message)
          (Nonce := Nonce)).Init {} params)) st := by
  rintro ⟨hpat, -, ⟨hpub1, hinit1⟩, ⟨hpub2, hinit2⟩⟩
  have hn1 : ∀ i x, HonestNode st.nodes i x →
      HonestNode (AbstractProtocol2Sum.state1 st).nodes i x.first := by
    intro i x hx
    rw [show (AbstractProtocol2Sum.state1 st).nodes = st.nodes.map
        (Option.map (·.first)) from nodes1_eq _, honestNode_map]
    exact ⟨x, hx, rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v ts _ hp
    rw [show st.extra.second.proposal =
      (AbstractProtocol2Sum.state2 st).extra.proposal from rfl, hinit2.2] at hp
    cases hp
  · intro x hx hn
    have h1 := hinit1.1 st.extra.first.sender x.first (by
      rw [show (AbstractProtocol2Sum.state1 st).nodes = st.nodes.map
          (Option.map (·.first)) from nodes1_eq _, honestNode_map]
      exact ⟨x, hx, rfl⟩)
    rw [h1] at hn
    cases hn
  · intro i x hx
    rw [ProofBuilder.honestNodes_mapParams] at hpat
    obtain ⟨p, hp⟩ :=
      (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat i).1 ⟨x, hx⟩
    have h1 := hpub1 i (LBImplementation.pbParameters p)
      (by rw [computeParams0_mapParams]; exact honestNode_map.2 ⟨p, hp, rfl⟩)
    have h2 := hpub2 i (LBImplementation.pbParameters p)
      (by rw [computeParams1_mapParams]; exact honestNode_map.2 ⟨p, hp, rfl⟩)
    exact h2.symm.trans h1
  · intro v p _ hp
    rw [show st.extra.first.proposal =
      (AbstractProtocol2Sum.state1 st).extra.proposal from rfl, hinit1.2] at hp
    cases hp
  · intro x vp hx hc
    rw [hinit1.1 _ x.first (hn1 _ x hx)] at hc
    cases hc
  · intro i p hp
    exact hpub1 i (LBImplementation.pbParameters p)
      (by rw [computeParams0_mapParams]; exact honestNode_map.2 ⟨p, hp, rfl⟩)
  · intro id node hnode
    have hnode' : HonestNode (st.nodes.map (Option.map absNode)) id node := by
      rw [← semiInterpretNodes_eq codec st]
      exact hnode
    obtain ⟨n, hn, rfl⟩ := honestNode_map.1 hnode'
    have h1 := hinit1.1 id n.first (by
      rw [show (AbstractProtocol2Sum.state1 st).nodes = st.nodes.map
          (Option.map (·.first)) from nodes1_eq _, honestNode_map]
      exact ⟨n, hn, rfl⟩)
    have h2 := hinit2.1 id n.second (by
      rw [show (AbstractProtocol2Sum.state2 st).nodes = st.nodes.map
          (Option.map (·.second)) from nodes2_eq _, honestNode_map]
      exact ⟨n, hn, rfl⟩)
    show absNode n = _
    unfold absNode
    rw [h1, h2]
  · show (AbstractProtocol2Sum.state1 st).extra.proposal.map (·.1) = none
    rw [hinit1.2]
    rfl

theorem query_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : X2 AbstractPB.PrivateCall
      AbstractPB.PrivateCall) (st : State) (id : NodeID) (evt : Event)
    (qy : Query) :
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec Invar
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc)
      ((AbstractLB.spec (PC := AbstractLB.PrivateCall) (Message := Message)
        (Nonce := Nonce)).Qyp crypto codec {})
      interpretExtra interpretNode
      (LBImplementation.interface (M := Message)) st id
      evt qy := by
  rintro ⟨-, -, h2⟩
  simp only [AbstractPB.spec, AbstractPB.QueryValid] at h2
  rw [show (AbstractProtocol2Sum.state2 st).nodes = st.nodes.map
      (Option.map (·.second)) from nodes2_eq _, ifHonest_map] at h2
  show AbstractLB.QueryValid crypto (interp codec st) id evt _
  unfold AbstractLB.QueryValid
  simp only [interp_nodes, ifHonest_map]
  unfold ifHonest at h2 ⊢
  cases hx : st.nodes[id]? with
  | none => trivial
  | some o =>
    cases o with
    | none => trivial
    | some n =>
      simp only [hx] at h2 ⊢
      exact ⟨h2.1, fun v ts1 ts2 h => (h2.2.1 v ts1 ts2 h).1⟩

theorem notified_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : X2 AbstractPB.PrivateCall
      AbstractPB.PrivateCall) (st : State) (tr : Transition Nonce)
    (qy : Option Query)
    (hI2 : ∀ x, HonestNode st.nodes st.extra.first.sender x →
      x.first.notified = true → st.extra.second.proposal.isSome = true)
    (hI3 : ∀ i x, HonestNode st.nodes i x →
      st.extra.second.sender = st.extra.first.sender)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy) :
    ∀ x, HonestNode (cnext crypto codec pc st tr qy).nodes
      (cnext crypto codec pc st tr qy).extra.first.sender x →
      x.first.notified = true →
      (cnext crypto codec pc st tr qy).extra.second.proposal.isSome = true := by
  intro x' hx' hn'
  rw [cnext_sender1] at hx'
  obtain ⟨x, hx, rfl⟩ := cnext_honestNode crypto codec pc st tr qy _ x' hx'
  rw [cnext_proposal2]
  cases hp2 : st.extra.second.proposal with
  | some vp =>
    rw [AbstractPB.nextExtra_proposal_mono rd _ _ vp hp2]
    rfl
  | none =>
    cases hnx : x.first.notified with
    | true =>
      have h := hI2 x hx hnx
      rw [hp2] at h
      cases h
    | false =>
      have hn'' : (AbstractPB.nextNode rd crypto
          (AbstractProtocol2Sum.state1 st) (child1 crypto codec st tr qy)
          st.extra.first.sender x.first).notified = true := hn'
      have hne : AbstractPB.nextNode rd crypto
          (AbstractProtocol2Sum.state1 st) (child1 crypto codec st tr qy)
          st.extra.first.sender x.first ≠ x.first := by
        intro h
        rw [h, hnx] at hn''
        cases hn''
      rcases pb_nextNode_changed crypto _ _ _ _ hne with
        ⟨_, _, _, _, _, _, -, -, -, -, -, he⟩ |
        ⟨_, _, _, _, -, -, -, -, -, he⟩ | ⟨c, src, msg, ps, -, hb, hcs, -⟩
      · rw [he] at hn''
        simp only at hn''
        rw [hnx] at hn''
        cases hn''
      · rw [he] at hn''
        simp only at hn''
        rw [hnx] at hn''
        cases hn''
      · have hxg := honestNode_iff_getElem!.1 hx
        obtain ⟨ctx, l, htb, hl, -⟩ :=
          child1_local crypto codec st tr qy _ c _ hb
        obtain ⟨q, hq', -, -, hc4⟩ :=
          query_at crypto codec pc st tr qy _ ctx l x hqv htb hxg
        obtain ⟨⟨v, p⟩, hvp⟩ := Option.isSome_iff_exists.mp hcs
        obtain ⟨ts, hts⟩ := hc4 v p hvp
        obtain ⟨c2, hc2⟩ :=
          child2_of_child1_message crypto codec st tr qy _ c src msg ps hb
        obtain ⟨l2, hc2', -⟩ :=
          child2_present crypto codec st tr qy _ ctx l q htb ⟨x, hxg⟩ hq'
        rw [hc2] at hc2'
        injection hc2' with _ hcq hl2
        subst hcq
        have hs2 : st.extra.second.sender = st.extra.first.sender := hI3 _ x hx
        have hm : HonestNode (AbstractProtocol2Sum.state2 st).nodes
            (AbstractProtocol2Sum.state2 st).extra.sender x.second := by
          have := honestNode_second st _ x hx
          rw [show (AbstractProtocol2Sum.state2 st).extra.sender =
            st.extra.second.sender from rfl, hs2]
          exact this
        unfold AbstractPB.nextExtra
        rw [hc2]
        simp only [rd, AbstractPB.contextReader, LBImplementation.context2,
          hts, Option.map_some]
        rw [ite_eq_left ⟨hs2.symm, ⟨x.second, hm⟩, hp2⟩]
        rfl

theorem invar_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : X2 AbstractPB.PrivateCall
      AbstractPB.PrivateCall) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (hI : Invar crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy) :
    Invar crypto codec (ProofBuilder.next
      ((cvx (Nonce := Nonce)).extra' crypto codec pc)
      ((cvx (Nonce := Nonce)).node' crypto codec pc) st
      (restricted crypto codec tr qy)) := by
  show Invar crypto codec (cnext crypto codec pc st tr qy)
  obtain ⟨hI1, hI2, hI3, hI4, hI5⟩ := hI
  have hHS : AbstractPB.HonestSender
      (AbstractProtocol2Sum.state1 (cnext crypto codec pc st tr qy)) →
      AbstractPB.HonestSender (AbstractProtocol2Sum.state1 st) := by
    rw [cnext_state1]
    exact (pb_honestSender_next crypto _ _).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    intro v ts hHs hp
    have hHs0 := hHS hHs
    have hcn : AbstractPB.Certifiable crypto (AbstractProtocol2Sum.state1 st)
          (v, ByteArray.empty) →
        AbstractPB.Certifiable crypto
          (AbstractProtocol2Sum.state1 (cnext crypto codec pc st tr qy))
          (v, ByteArray.empty) := by
      rw [cnext_state1]
      exact AbstractPB.certifiable_next rd crypto _ _ _
    rw [cnext_proposal2] at hp
    cases hp2 : st.extra.second.proposal with
    | some vt =>
      have hm := AbstractPB.nextExtra_proposal_mono rd
        (AbstractProtocol2Sum.state2 st) (child2 crypto codec st tr qy) vt hp2
      rw [hm] at hp
      cases hp
      obtain ⟨h1, h2⟩ := hI1 v ts hHs0 hp2
      exact ⟨h1, hcn h2⟩
    | none =>
      have hne : AbstractPB.nextExtra rd (AbstractProtocol2Sum.state2 st)
          (child2 crypto codec st tr qy) ≠
            (AbstractProtocol2Sum.state2 st).extra := by
        intro h
        rw [h, show (AbstractProtocol2Sum.state2 st).extra.proposal =
          st.extra.second.proposal from rfl, hp2] at hp
        cases hp
      obtain ⟨v', ts', d, c, hb, hd, hsS, -, hc, he⟩ :=
        pb_nextExtra_changed _ _ hne
      rw [he] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨s2, hs2⟩ := hsS
      rw [← hd] at hs2
      obtain ⟨x, hx⟩ := present_of_state2 st d s2 hs2
      have hds : d = st.extra.first.sender := by
        rw [hd]
        exact hI3 d x (getElem!_some hx)
      obtain ⟨ctx, l, htb, -, hctx⟩ :=
        child2_local crypto codec st tr qy d c _ hb
      obtain ⟨q, hq', hc2, hc3, -⟩ :=
        query_at crypto codec pc st tr qy d ctx l x hqv htb hx
      rw [hctx ⟨x, hx⟩ q hq'] at hc
      simp only [LBImplementation.context2, Option.map_eq_some_iff] at hc
      obtain ⟨⟨v0, p0, ts0⟩, hcc, hvt⟩ := hc
      simp only [Prod.mk.injEq] at hvt
      obtain ⟨rfl, rfl⟩ := hvt
      obtain ⟨hxc, -⟩ := hc2 _ _ _ hcc
      have hx' := getElem!_some hx
      rw [hds] at hx'
      have hp1 := hI5 x _ hx' hxc
      have hp0 := hI4 _ _ hHs0 hp1
      subst hp0
      obtain ⟨h1, h2⟩ := (hc3 _ _ _).1 (hc2 _ _ _ hcc).2
      exact ⟨h1, hcn h2⟩
  · exact notified_next crypto codec pc st tr qy hI2 hI3 hqv
  ·
    intro i x' hx'
    obtain ⟨x, hx, -⟩ := cnext_honestNode crypto codec pc st tr qy i x' hx'
    rw [cnext_sender1, cnext_sender2]
    exact hI3 i x hx
  ·
    intro v p hHs hp
    have hHs0 := hHS hHs
    rw [cnext_proposal1] at hp
    cases hp1 : st.extra.first.proposal with
    | some vp =>
      have hm := AbstractPB.nextExtra_proposal_mono rd
        (AbstractProtocol2Sum.state1 st) (child1 crypto codec st tr qy) vp hp1
      rw [hm] at hp
      cases hp
      exact hI4 v p hHs0 hp1
    | none =>
      have hne : AbstractPB.nextExtra rd (AbstractProtocol2Sum.state1 st)
          (child1 crypto codec st tr qy) ≠
            (AbstractProtocol2Sum.state1 st).extra := by
        intro h
        rw [h, show (AbstractProtocol2Sum.state1 st).extra.proposal =
          st.extra.first.proposal from rfl, hp1] at hp
        cases hp
      obtain ⟨v', p', d, c, hb, hd, hsS, -, hc, he⟩ :=
        pb_nextExtra_changed _ _ hne
      rw [he] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨s1, hs1⟩ := hsS
      rw [← hd] at hs1
      obtain ⟨x, hx⟩ := present_of_state1 st d s1 hs1
      obtain ⟨ctx, l, htb, -, hctx⟩ :=
        child1_local crypto codec st tr qy d c _ hb
      obtain ⟨q, hq', -⟩ :=
        query_at crypto codec pc st tr qy d ctx l x hqv htb hx
      rw [hctx ⟨x, hx⟩ q hq'] at hc
      simp only [LBImplementation.context1, Option.map_eq_some_iff,
        Prod.mk.injEq] at hc
      obtain ⟨_, _, _, rfl⟩ := hc
      rfl
  ·
    intro x' vp hx' hc'
    rw [cnext_sender1] at hx'
    obtain ⟨x, hx, rfl⟩ := cnext_honestNode crypto codec pc st tr qy _ x' hx'
    rw [cnext_proposal1]
    apply AbstractPB.nextExtra_proposal_mono
    have hc'' : (AbstractPB.nextNode rd crypto
        (AbstractProtocol2Sum.state1 st) (child1 crypto codec st tr qy)
        st.extra.first.sender x.first).cert = some vp := hc'
    cases hcx : x.first.cert with
    | some vp0 =>
      rw [AbstractPB.nextNode_cert_mono rd crypto _ _ _ _ vp0 hcx] at hc''
      cases hc''
      exact hI5 x _ hx hcx
    | none =>
      exact pb_sender_cert crypto _ _ _ vp (honestNode_first st _ x hx) hcx hc''

theorem transition_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : X2 AbstractPB.PrivateCall
      AbstractPB.PrivateCall) (st : State) (tr : Transition Nonce)
    (qy : Option Query) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar interpretExtra interpretNode
      interpretTransition ((cvx (Nonce := Nonce)).extra' crypto codec pc)
      ((AbstractLB.spec (PC := AbstractLB.PrivateCall) (Message := Message)
        (Nonce := Nonce)).extra' crypto codec {})
      ((cvx (Nonce := Nonce)).node' crypto codec pc)
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) (fun _ _ => True) st tr
      qy := by
  rintro ⟨hI, hqv, -⟩
  have hq := queryFacts crypto codec pc st tr qy hqv
  refine ⟨invar_next crypto codec pc st tr qy hI hqv, ?_⟩
  rcases tr with ⟨⟨g⟩ | ⟨dest, ctx, l⟩, abs⟩
  · cases g
    rfl
  · exact extra_step crypto codec st ⟨.local_ dest ctx l, abs⟩ qy hq

theorem transition_node_condition_at {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (pc : X2 AbstractPB.PrivateCall AbstractPB.PrivateCall) (st : State)
    (tr : Transition Nonce) (qy : Option Query) (id : NodeID) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar interpretExtra interpretNode
      interpretTransition ((cvx (Nonce := Nonce)).extra' crypto codec pc)
      ((AbstractLB.spec (PC := AbstractLB.PrivateCall) (Message := Message)
        (Nonce := Nonce)).extra' crypto codec {})
      ((cvx (Nonce := Nonce)).node' crypto codec pc)
      ((AbstractLB.spec (PC := AbstractLB.PrivateCall) (Message := Message)
        (Nonce := Nonce)).node' crypto codec {})
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) (fun _ _ => True) st tr qy
      id := by
  intro h
  obtain ⟨-, hqv, -, hs, -⟩ := h
  have hq := queryFacts crypto codec pc st tr qy hqv
  have hn : st.nodes[id]! = some (st.nodes[id]!.get hs) := by simp
  rcases tr with ⟨⟨g⟩ | ⟨dest, ctx, l⟩, abs⟩
  · rfl
  · generalize st.nodes[id]!.get hs = n at hn ⊢
    show absNode ⟨_, _⟩ = AbstractLB.nextNode2 crypto (interp codec st) _ id
      (AbstractLB.nextNode1 (interp codec st) _ id (absNode n))
    rw [node1_step crypto codec st ⟨.local_ dest ctx l, abs⟩ qy id n hn,
      node2_step crypto codec st ⟨.local_ dest ctx l, abs⟩ qy hq id n hn _ rfl
        rfl]
    rfl

theorem honest_eq1 (codec : Codec.Bytes Message) (st : State) :
    AbstractPB.honest (AbstractProtocol2Sum.state1 st) =
      AbstractLB.honest (interp codec st) := by
  simp only [AbstractPB.honest, AbstractLB.honest, interp_nodes,
    AbstractProtocol2Sum.state1, nodes1_eq, List.length_map, honestNode_map]
  apply Finset.filter_congr
  intro i _
  constructor
  · rintro ⟨_, n, hn, rfl⟩
    exact ⟨_, n, hn, rfl⟩
  · rintro ⟨_, n, hn, rfl⟩
    exact ⟨_, n, hn, rfl⟩

theorem honest_eq2 (codec : Codec.Bytes Message) (st : State) :
    AbstractPB.honest (AbstractProtocol2Sum.state2 st) =
      AbstractLB.honest (interp codec st) := by
  simp only [AbstractPB.honest, AbstractLB.honest, interp_nodes,
    AbstractProtocol2Sum.state2, nodes2_eq, List.length_map, honestNode_map]
  apply Finset.filter_congr
  intro i _
  constructor
  · rintro ⟨_, n, hn, rfl⟩
    exact ⟨_, n, hn, rfl⟩
  · rintro ⟨_, n, hn, rfl⟩
    exact ⟨_, n, hn, rfl⟩

theorem honestNode_unique {T : Type} {l : List (Option T)} {i : Nat} {a b : T}
    (ha : HonestNode l i a) (hb : HonestNode l i b) : a = b := by
  unfold HonestNode at ha hb
  rw [ha] at hb
  cases hb
  rfl

theorem measure_at (codec : Codec.Bytes Message) (task : AbstractLB.Task)
    (st : State) (x : CSig.Node)
    (hx : HonestNode st.nodes st.extra.first.sender x) :
    measure_ codec task st =
      if x.first.cert = none then (3, .extraF (.first .certifyF))
      else if st.extra.second.proposal = none then
        (2, .extraF (.first .notifyF))
      else if x.second.cert = none then (1, .extraF (.second .certifyF))
      else (0, .extraF (.second .certifyF)) := by
  unfold measure_
  unfold HonestNode at hx
  rw [hx]

theorem task_core {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : X2 AbstractPB.PrivateCall
      AbstractPB.PrivateCall) (atask : AbstractLB.Task) (st : State)
    (tr : Transition Nonce) (qy : Option Query) (hI : Invar crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy) :
    AbstractLB.Fair crypto atask (interp codec st)
        { base := tr.base, abs := interpretTransition crypto codec st tr qy } ∨
      Orders.Nat_ (measure_ codec atask (cnext crypto codec pc st tr qy)).1
        (measure_ codec atask st).1 ∨
      (¬ProofBuilder.Fair ((cvx (Nonce := Nonce)).Fair crypto codec pc)
          (measure_ codec atask st).2 st (restricted crypto codec tr qy) ∧
        (measure_ codec atask st).1 =
          (measure_ codec atask (cnext crypto codec pc st tr qy)).1 ∧
        (measure_ codec atask st).2 =
          (measure_ codec atask (cnext crypto codec pc st tr qy)).2) := by
  cases atask
  obtain ⟨-, hI2, hI3, -, -⟩ := hI
  by_cases hE : AbstractLB.CertifyEnabled crypto (interp codec st)
  swap
  · exact Or.inl (fun h => absurd h hE)
  obtain ⟨hthr, hprop, s, hs, hscert⟩ := hE
  rw [interp_nodes, honestNode_map] at hs
  obtain ⟨x, hx, rfl⟩ := hs
  replace hx : HonestNode st.nodes st.extra.first.sender x := hx
  have hxc2 : x.second.cert = none := hscert
  have hthr1 : crypto.threshold ≤
      (AbstractPB.honest (AbstractProtocol2Sum.state1 st)).card := by
    rw [honest_eq1 codec]
    exact hthr
  have hthr2 : crypto.threshold ≤
      (AbstractPB.honest (AbstractProtocol2Sum.state2 st)).card := by
    rw [honest_eq2 codec]
    exact hthr
  have hprop1 : (AbstractProtocol2Sum.state1 st).extra.proposal.isSome =
      true := by
    have h : (st.extra.first.proposal.map (·.1)).isSome = true := hprop
    rwa [Option.isSome_map] at h
  have hx1 := honestNode_first st _ x hx
  have hs2 : st.extra.second.sender = st.extra.first.sender := hI3 _ x hx
  have hx2 : HonestNode (AbstractProtocol2Sum.state2 st).nodes
      (AbstractProtocol2Sum.state2 st).extra.sender x.second := by
    have := honestNode_second st _ x hx
    rw [show (AbstractProtocol2Sum.state2 st).extra.sender =
      st.extra.second.sender from rfl, hs2]
    exact this
  have hx' : HonestNode (cnext crypto codec pc st tr qy).nodes
      (cnext crypto codec pc st tr qy).extra.first.sender
      (stepNode crypto codec st tr qy st.extra.first.sender x) := by
    rw [cnext_sender1]
    exact cnext_honestNode_of crypto codec pc st tr qy _ x hx
  have hm := measure_at codec .certifyF st x hx
  have hm' := measure_at codec .certifyF _ _ hx'
  have hcert1 : ∀ vp, x.first.cert = some vp →
      (stepNode crypto codec st tr qy st.extra.first.sender x).first.cert =
        some vp :=
    fun vp h => AbstractPB.nextNode_cert_mono rd crypto _ _ _ _ vp h
  have hprop2 : ∀ vp, st.extra.second.proposal = some vp →
      (cnext crypto codec pc st tr qy).extra.second.proposal = some vp := by
    intro vp h
    rw [cnext_proposal2]
    exact AbstractPB.nextExtra_proposal_mono rd _ _ vp h
  cases hc1 : x.first.cert with
  | none =>
    have hEn : AbstractPB.CertifyEnabled crypto
        (AbstractProtocol2Sum.state1 st) := ⟨hthr1, hprop1, x.first, hx1, hc1⟩
    rw [hc1] at hm
    simp only [↓reduceIte] at hm
    by_cases hC : AbstractPB.Certifies rd crypto
        (AbstractProtocol2Sum.state1 st) (child1 crypto codec st tr qy)
    · right; left
      obtain ⟨s', hs', hsc⟩ := hC
      rw [honestNode_unique hs' hx1] at hsc
      obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp hsc
      have hc1' : (stepNode crypto codec st tr qy st.extra.first.sender
          x).first.cert = some vp := hvp
      rw [hm, hm']
      simp only [hc1', reduceCtorEq, ↓reduceIte]
      show _ < 3
      split_ifs <;> decide
    · right; right
      have hc1' : (stepNode crypto codec st tr qy st.extra.first.sender
          x).first.cert = none := by
        cases h : (stepNode crypto codec st tr qy st.extra.first.sender
            x).first.cert with
        | none => rfl
        | some vp =>
          exact absurd ⟨x.first, hx1, by
            show ((stepNode crypto codec st tr qy st.extra.first.sender
              x).first.cert).isSome = true
            rw [h]
            rfl⟩ hC
      rw [hm, hm', hc1']
      simp only [↓reduceIte]
      exact ⟨fun h => hC (h hEn), trivial, trivial⟩
  | some vp1 =>
    rw [hc1] at hm
    rw [hm', hcert1 vp1 hc1]
    cases hp2 : st.extra.second.proposal with
    | none =>
      rw [hp2] at hm
      simp only [reduceCtorEq, ↓reduceIte] at hm ⊢
      have hnf : x.first.notified = false := by
        cases h : x.first.notified with
        | false => rfl
        | true =>
          have := hI2 x hx h
          rw [hp2] at this
          cases this
      have hEn : AbstractPB.NotifyEnabled (AbstractProtocol2Sum.state1 st) :=
        ⟨x.first, hx1, by rw [hc1]; rfl, hnf⟩
      by_cases hN : AbstractPB.Notifies rd crypto
          (AbstractProtocol2Sum.state1 st) (child1 crypto codec st tr qy)
      · right; left
        obtain ⟨s', hs', hsn⟩ := hN
        rw [honestNode_unique hs' hx1] at hsn
        have hsome := notified_next crypto codec pc st tr qy hI2 hI3 hqv _ hx'
          hsn
        obtain ⟨vp2, hvp2⟩ := Option.isSome_iff_exists.mp hsome
        rw [hm]
        simp only [hvp2, reduceCtorEq, ↓reduceIte]
        show _ < 2
        split_ifs <;> decide
      · cases hp2' : (cnext crypto codec pc st tr qy).extra.second.proposal
          with
        | some vp2 =>
          right; left
          rw [hm]
          simp only [reduceCtorEq, ↓reduceIte]
          show _ < 2
          split_ifs <;> decide
        | none =>
          right; right
          rw [hm]
          simp only [↓reduceIte]
          exact ⟨fun h => hN (h hEn), trivial, trivial⟩
    | some vp2 =>
      rw [hp2, hxc2] at hm
      simp only [reduceCtorEq, ↓reduceIte] at hm
      rw [hprop2 vp2 hp2]
      simp only [reduceCtorEq, ↓reduceIte]
      have hEn : AbstractPB.CertifyEnabled crypto
          (AbstractProtocol2Sum.state2 st) :=
        ⟨hthr2, by
          show st.extra.second.proposal.isSome = true
          rw [hp2]
          rfl, x.second, hx2, hxc2⟩
      by_cases hC : AbstractPB.Certifies rd crypto
          (AbstractProtocol2Sum.state2 st) (child2 crypto codec st tr qy)
      · left
        intro _
        obtain ⟨s', hs', hsc⟩ := hC
        rw [honestNode_unique hs' hx2] at hsc
        have hq := queryFacts crypto codec pc st tr qy hqv
        have hn : st.nodes[st.extra.first.sender]! = some x :=
          honestNode_iff_getElem!.1 hx
        refine ⟨absNode x, ?_, ?_⟩
        · rw [interp_nodes, honestNode_map]
          exact ⟨x, hx, rfl⟩
        · show (AbstractLB.nextNode2 crypto (interp codec st) _ _
            (AbstractLB.nextNode1 (interp codec st) _ _
                (absNode x))).cert.isSome
            = true
          rw [node1_step crypto codec st tr qy (interp codec st).extra.sender x
              hn,
            node2_step crypto codec st tr qy hq (interp codec st).extra.sender x
              hn _ rfl rfl]
          rw [show (AbstractProtocol2Sum.state2 st).extra.sender =
            st.extra.second.sender from rfl, hs2] at hsc
          exact hsc
      · right; right
        have hc2' : (stepNode crypto codec st tr qy st.extra.first.sender
            x).second.cert = none := by
          cases h : (stepNode crypto codec st tr qy st.extra.first.sender
              x).second.cert with
          | none => rfl
          | some vp =>
            refine absurd ⟨x.second, hx2, ?_⟩ hC
            rw [show (AbstractProtocol2Sum.state2 st).extra.sender =
              st.extra.second.sender from rfl, hs2]
            show ((stepNode crypto codec st tr qy st.extra.first.sender
              x).second.cert).isSome = true
            rw [h]
            rfl
        rw [hm, hc2']
        simp only [↓reduceIte]
        exact ⟨fun h => hC (h hEn), trivial, trivial⟩

theorem task_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : X2 AbstractPB.PrivateCall
      AbstractPB.PrivateCall) (atask : AbstractLB.Task) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar Orders.Nat_ interpretExtra
      interpretNode interpretTransition measure_
      ((cvx (Nonce := Nonce)).extra' crypto codec pc)
      ((cvx (Nonce := Nonce)).node' crypto codec pc)
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc)
      ((cvx (Nonce := Nonce)).Fair crypto codec pc)
      ((AbstractLB.spec (PC := AbstractLB.PrivateCall) (Message := Message)
        (Nonce := Nonce)).Fair crypto codec {})
      (fun _ _ => True) atask st tr qy := by
  rintro ⟨hI, hqv, -⟩
  exact task_core crypto codec pc atask st tr qy hI hqv

theorem context_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : X2 AbstractPB.PrivateCall
      AbstractPB.PrivateCall) (st : State) (tr : Transition Nonce)
    (qy : Option Query) :
    ProofBuilder.TransparentSemiReducedConditionsContextAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar interpretExtra interpretNode
      interpretTransition ((cvx (Nonce := Nonce)).Qyp crypto codec pc)
      (ProofBuilder.ContextStepAt (proof (Nonce := Nonce)).cContextStep crypto
        codec pc)
      (fun _ _ => True) st tr qy := by
  rintro ⟨hI, hqv, -⟩
  obtain ⟨hI1, -, hI3, -, -⟩ := hI
  show AbstractPB.ContextStep rd (AbstractProtocol2Sum.state1 st)
      (child1 crypto codec st tr qy) ∧
    AbstractPB.ContextStep rd (AbstractProtocol2Sum.state2 st)
      (child2 crypto codec st tr qy)
  constructor
  · unfold AbstractPB.ContextStep
    split
    · next dest c src msg ps hb =>
      rintro ⟨n, hn⟩ - v p -
      obtain ⟨ctx, l, htb, -, hctx⟩ :=
        child1_local crypto codec st tr qy dest c _ hb
      obtain ⟨x, hx⟩ := present_of_state1 st dest n hn
      obtain ⟨q, hq', -⟩ :=
        query_at crypto codec pc st tr qy dest ctx l x hqv htb hx
      rw [hctx ⟨x, hx⟩ q hq']
      rfl
    · trivial
  · unfold AbstractPB.ContextStep
    split
    · next dest c src msg ps hb =>
      rintro ⟨n, hn⟩ hHs2 v ts hp
      obtain ⟨ctx, l, htb, -, hctx⟩ :=
        child2_local crypto codec st tr qy dest c _ hb
      obtain ⟨x, hx⟩ := present_of_state2 st dest n hn
      obtain ⟨q, hq', -, hc3, -⟩ :=
        query_at crypto codec pc st tr qy dest ctx l x hqv htb hx
      rw [hctx ⟨x, hx⟩ q hq']
      show q.first.verifyCert v ByteArray.empty ts = true
      exact (hc3 v _ ts).2 (hI1 v ts (honestSender_12 st hI3 hHs2) hp)
    · trivial

theorem proof_ok {Nonce : Type} :
    ProofBuilder.EdgeOk (proof (Nonce := Nonce)) := by
  intro pcall crypto _ codec params _
  obtain ⟨hs1, hs2, hs3, hs4⟩ := side_conditions (Nonce := Nonce) crypto codec
  exact ⟨param_refinement params, Orders.nat_spec, ProofBuilder.relation_eq,
    hs1, hs2, hs3, hs4,
    fun st => state_condition_at crypto codec pcall params st,
    fun st id evt qy => query_condition_at crypto codec pcall st id evt qy,
    fun st tr qy => transition_condition_at crypto codec pcall st tr qy,
    fun st tr qy id =>
      transition_node_condition_at crypto codec pcall st tr qy id,
    fun atask st tr qy => task_condition_at crypto codec pcall atask st tr qy,
    fun st tr qy => context_condition_at crypto codec pcall st tr qy⟩

end Async.LBRestriction
