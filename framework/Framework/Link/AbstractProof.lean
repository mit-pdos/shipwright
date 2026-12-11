import Framework.Link.Abstract
import Framework.HonestNodeProof
import Framework.Netaux.NetworkAbstractionProof

open Runtime (NodeID Time Event)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace ProofBuilder

theorem honestNodes_spec {T : Type} (nodes : List (Option T)) :
    nodes.length = (honestNodes nodes).length :=
  EnumeratedNetwork.honestNodes_spec nodes

theorem nextNodes_spec {ExtraState ExtraTransition Node Context Nonce : Type}
    (nextNode : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (st : AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) :
    (nextNodes nextNode st tr).length = st.nodes.length := by
  simp [nextNodes]

theorem semiInterpretNodes_spec {Message ExtraState1 Node1 Node2 : Type}
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (codec : Codec.Bytes Message) (st : AbstractState ExtraState1 Node1) :
    (semiInterpretNodes refn codec st).length = st.nodes.length := by
  simp [semiInterpretNodes]

theorem TransparentSemiReducedConditionsStateAt.initAt
    {Nonce Message PP1 PP2 PC1 PC2 : Type} {S1 : Sig PP1 PC1 Message}
    {S2 : Sig PP2 PC2 Message}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes Message}
    {refst : Codec.Bytes Message → S1.State → S2.ExtraState}
    {refn : Codec.Bytes Message → S1.State → NodeID → S1.Node → S2.Node}
    {invar : Cryptosystem Nonce → Codec.Bytes Message → S1.State → Prop}
    {init1 : S1.State → Prop} {init2 : S2.State → Prop}
    {tickOk1 : S1.State → Prop} {tickOk2 : S2.State → Prop}
    {st : S1.State} (cparams : List (Option PP1)) {params : List (Option PP2)}
    (h : TransparentSemiReducedConditionsStateAt crypto codec refst refn invar
      init1 init2 tickOk1
      tickOk2 st) (hpub : ∀ a b : S2.Pub, a = b := by intros; rfl) :
    TransparentSemiReducedConditionsStateAt crypto codec refst refn invar
      (InitAt cparams init1) (PublicInit params init2) tickOk1 tickOk2 st :=
  ⟨fun hi => ⟨(h.1 hi.2.2).1, fun _ _ _ => hpub _ _, (h.1 hi.2.2).2⟩, h.2⟩

theorem TransparentSemiReducedConditionsState.initAt
    {Nonce Message PP1 PP2 PC1 PC2 : Type} {S1 : Sig PP1 PC1 Message}
    {S2 : Sig PP2 PC2 Message}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes Message}
    {refst : Codec.Bytes Message → S1.State → S2.ExtraState}
    {refn : Codec.Bytes Message → S1.State → NodeID → S1.Node → S2.Node}
    {invar : Cryptosystem Nonce → Codec.Bytes Message → S1.State → Prop}
    {init1 : S1.State → Prop} {init2 : S2.State → Prop}
    {tickOk1 : S1.State → Prop}
    {tickOk2 : S2.State → Prop} (cparams : List (Option PP1))
    {params : List (Option PP2)}
    (h : TransparentSemiReducedConditionsState crypto codec refst refn invar
      init1 init2 tickOk1
      tickOk2) (hpub : ∀ a b : S2.Pub, a = b := by intros; rfl) :
    TransparentSemiReducedConditionsState crypto codec refst refn invar
      (InitAt cparams init1) (PublicInit params init2) tickOk1 tickOk2 :=
  fun st => (h st).initAt cparams hpub

theorem relation_eq {T : Type} : Equivalence_.Relation (fun x y : T => x = y) :=
  ⟨fun _ _ => ⟨Eq.symm, Eq.symm⟩, fun _ _ _ h => h.1.trans h.2⟩

theorem queryValidCompatible_eq {ExtraState Query : Type}
    (qyp : ExtraState → NodeID → Event → Query → Prop) :
    QueryValidCompatible (fun q q' : Query => q = q') qyp := by
  intro st id evt qy qy' h
  subst h
  exact Iff.rfl

theorem programHandleValidAt_eq {PP N C NN M Q : Type}
    (cprog : NetworkAbstraction.Program PP N M C) (iface : Interface N M Q)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (eqvqy : Q → Q → Prop) (node : N)
    (inputb : Runtime.Input Buffer C LazySignature) (ctx : C)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (h : ProgramHandleValidAt cprog iface crypto codec (fun _ _ => False) eqvqy
      node inputb ctx honest signed time) :
    ProgramHandleValidAt cprog iface crypto codec (fun c c' => c = c') eqvqy
      node inputb ctx honest signed time := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  refine ⟨h1, h2, h3, fun hc => ?_, h5⟩
  subst hc
  rfl

theorem programHandleValid_eq {PP N C NN M Q : Type}
    (prog : NetworkAbstraction.Program PP N M C) (iface : Interface N M Q)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (eqvqy : Q → Q → Prop)
    (h : ProgramHandleValid prog iface crypto codec (fun _ _ => False) eqvqy) :
    ProgramHandleValid prog iface crypto codec (fun c c' => c = c') eqvqy :=
  fun node input ctx honest signed time =>
    programHandleValidAt_eq prog iface crypto codec eqvqy node input ctx
      honest signed time (h node input ctx honest signed time)

theorem queryContextCompatible_eq {Message Context1 Context2 Query1 : Type}
    (codec : Codec.Bytes Message)
    (fn : ProgramQuery.TransparentContext Message Query1 Context1 Context2) :
    QueryContextCompatible codec fn (fun q q' : Query1 => q = q')
      (fun c c' : Context1 => c = c') := by
  intro evt ctx qy qy' h
  subst h
  rfl

theorem queryEquivalencePreserved_eq {Message Query1 Query2 : Type}
    (codec : Codec.Bytes Message)
    (iface2 : ProgramQuery.TransparentInterface Message Query1 Query2) :
    QueryEquivalencePreserved codec (fun q q' : Query1 => q = q')
      (fun q q' : Query2 => q = q') iface2 := by
  intro evt qy qy' h
  subst h
  rfl

theorem contextEquivalencePreserved_eq {Message Query Context1 Context2 : Type}
    (codec : Codec.Bytes Message)
    (fn : ProgramQuery.TransparentContext Message Query Context1 Context2) :
    ContextEquivalencePreserved codec fn (fun q q' : Query => q = q')
      (fun c c' : Context1 => c = c') (fun c c' : Context2 => c = c') := by
  intro evt qy ctx ctx' h
  obtain ⟨-, h⟩ := h
  subst h
  rfl

end ProofBuilder
