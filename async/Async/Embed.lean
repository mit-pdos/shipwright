import Framework.Linkaux.Spec
import Framework.Linkaux.Spec2
import Async.Std.Program.ProgramBuilderSum2
import Async.Std.Program.ProgramBuilderSum3

namespace Async.Embed

def event : Async.Runtime.Event → _root_.Runtime.Event
  | .interrupt => .interrupt
  | .message msg sigs => .message msg sigs

def procedures {E L : Type} (p : Async.Runtime.Procedures E L) :
    _root_.Runtime.Procedures E L :=
  { sign := p.sign, verify := p.verify, hash := p.hash,
    transmit := p.transmit, clock := fun _ => 0 }

def input {E C L : Type} (i : Async.Runtime.Input E C L) :
    _root_.Runtime.Input E C L :=
  { sys := procedures i.sys, env := i.env, ctx := i.ctx, evt := event i.evt }

def handler {N E C L : Type} (h : _root_.Runtime.Handler N E C L) :
    Async.Runtime.Handler N E C L :=
  fun node i => h node (input i)

def program {PP N E C L : Type} (p : _root_.Runtime.Program PP N E C L) :
    Async.Runtime.Program PP N E C L :=
  { init := p.init, handle := handler p.handle }

def programT {PP N E M C L : Type}
    (p : _root_.ProgramCodec.ProgramT PP N E M C L) :
    Async.ProgramCodec.ProgramT PP N E M C L :=
  { init := p.init, empty := p.empty,
    handle := fun codec => handler (p.handle codec) }

def cryptography {L : Type} (c : Async.ProgramQuery.Cryptography L) :
    _root_.ProgramQuery.Cryptography L :=
  { sign := c.sign, verify := c.verify, hash := c.hash }

def queryInput {L : Type} (i : Async.ProgramQuery.Input L) :
    _root_.ProgramQuery.Input L :=
  { sys := cryptography i.sys, evt := event i.evt }

def interface {N M L Q : Type} (qy : _root_.ProgramQuery.Interface N M L Q) :
    Async.ProgramQuery.Interface N M L Q :=
  fun codec node i => qy codec node (queryInput i)

def queryProcedures {L : Type} (p : Async.Runtime.QueryProcedures L) :
    _root_.Runtime.QueryProcedures L :=
  { sign := p.sign, verify := p.verify, hash := p.hash }

def runtimeQueryInput {L : Type} (i : Async.Runtime.QueryInput L) :
    _root_.Runtime.QueryInput L :=
  { sys := queryProcedures i.sys, evt := event i.evt }

def queryHandler {N L Q : Type} (qh : _root_.Runtime.QueryHandler N L Q) :
    Async.Runtime.QueryHandler N L Q :=
  fun node i => qh node (runtimeQueryInput i)

def transparentContext {M Q1 C1 C2 : Type}
    (fn : _root_.ProgramQuery.TransparentContext M Q1 C1 C2) :
    Async.ProgramQuery.TransparentContext M Q1 C1 C2 :=
  fun codec evt qy ctx => fn codec (event evt) qy ctx

def transparentInterface {M Q1 Q2 : Type}
    (iface : _root_.ProgramQuery.TransparentInterface M Q1 Q2) :
    Async.ProgramQuery.TransparentInterface M Q1 Q2 :=
  fun codec evt qy => iface codec (event evt) qy

def argument {C L : Type} (arg : Async.ProgramQuery.Argument C L) :
    _root_.ProgramQuery.Argument C L :=
  { sys := cryptography arg.sys, ctx := arg.ctx, evt := event arg.evt }

def leaf {PP N E M C L Q : Type}
    (l : _root_.ProgramBuilder.Leaf PP N E M C L Q) :
    Async.ProgramBuilder.Leaf PP N E M C L Q :=
  { pp0 := l.pp0, init := l.init, empty := l.empty,
    handle := fun codec => handler (l.handle codec),
    iface := interface l.iface, codec := l.codec }

def edge {M PP PP' C Q C' Q' : Type}
    (e : _root_.ProgramBuilder.Edge M PP PP' C Q C' Q') :
    Async.ProgramBuilder.Edge M PP PP' C Q C' Q' :=
  { pp0 := e.pp0, pp := e.pp, ctx := transparentContext e.ctx,
    qy := transparentInterface e.qy }

def tree1 {PP PP' N E M C L Q C' Q' : Type}
    (t : _root_.ProgramBuilder.Tree1 PP PP' N E M C L Q C' Q') :
    Async.ProgramBuilder.Tree1 PP PP' N E M C L Q C' Q' :=
  { leaf := leaf t.leaf, edge := edge t.edge }

theorem build_leaf {PP N E M C L Q : Type}
    (l : _root_.ProgramBuilder.Leaf PP N E M C L Q) :
    Async.ProgramBuilder.build (leaf l) =
      (program (_root_.ProgramBuilder.build l).1,
        queryHandler (_root_.ProgramBuilder.build l).2) := by
  simp only [Async.ProgramBuilder.build,
      _root_.ProgramBuilder.build, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext node i
  obtain ⟨sys, evt⟩ := i
  cases evt <;> rfl

theorem fold1_tree1 {PP PP' N E M C L Q C' Q' : Type}
    (t : _root_.ProgramBuilder.Tree1 PP PP' N E M C L Q C' Q') :
    Async.ProgramBuilder.fold1 (tree1 t) =
      leaf (_root_.ProgramBuilder.fold1 t) :=
  rfl

theorem JoinProgram.eventFor_event {Key Msg : Type}
    [DecidableEq Key] (key : Key)
    (dec : _root_.Runtime.Message → Option (Key × Msg))
    (evt : Async.Runtime.Event) :
    event (Async.JoinProgram.eventFor key dec evt) =
      _root_.JoinProgram.eventFor key dec (event evt) := by
  cases evt with
  | interrupt => rfl
  | message msg sigs =>
    simp only [Async.JoinProgram.eventFor, _root_.JoinProgram.eventFor, event]
    rcases dec msg with _ | km
    · rfl
    · by_cases h : km.1 = key <;> simp [h]

theorem ProgramBuilderSum2.eventFor_event {M1 M2 : Type}
    (dec : Codec.Decoder (JoinProgram2Sum.U2 M1 M2) Codec.BytesT) (tag : Nat)
    (evt : Async.Runtime.Event) :
    event (Async.ProgramBuilderSum2.eventFor dec tag evt) =
      _root_.ProgramBuilderSum2.eventFor dec tag (event evt) := by
  cases evt with
  | interrupt => rfl
  | message msg sigs =>
    simp only [Async.ProgramBuilderSum2.eventFor,
      _root_.ProgramBuilderSum2.eventFor, event]
    rcases dec msg with _ | u
    · rfl
    · by_cases h : _root_.ProgramBuilderSum2.tagOf u = tag <;> simp [h]

theorem ProgramBuilderSum3.eventFor_event {M1 M2 M3 : Type}
    (dec : Codec.Decoder (JoinProgram3.U3 M1 M2 M3) Codec.BytesT) (tag : Nat)
    (evt : Async.Runtime.Event) :
    event (Async.ProgramBuilderSum3.eventFor dec tag evt) =
      _root_.ProgramBuilderSum3.eventFor dec tag (event evt) := by
  cases evt with
  | interrupt => rfl
  | message msg sigs =>
    simp only [Async.ProgramBuilderSum3.eventFor,
      _root_.ProgramBuilderSum3.eventFor, event]
    rcases dec msg with _ | u
    · rfl
    · by_cases h : _root_.ProgramBuilderSum3.tagOf u = tag <;> simp [h]

theorem fold2_leaf {E L PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 : Type}
    (p1 : _root_.ProgramBuilder.Leaf PP1 N1 E M1 C1 L Q1)
    (p2 : _root_.ProgramBuilder.Leaf PP2 N2 E M2 C2 L Q2) :
    Async.ProgramBuilderSum2.fold2 ⟨leaf p1, leaf p2⟩ =
      leaf (_root_.ProgramBuilderSum2.fold2 ⟨p1, p2⟩) := by
  simp only [Async.ProgramBuilderSum2.fold2, _root_.ProgramBuilderSum2.fold2,
    leaf, Async.ProgramBuilder.Leaf.mk.injEq, true_and]
  constructor
  · funext codec node i
    simp only [Async.ProgramBuilderSum2.handle2,
      _root_.ProgramBuilderSum2.handle2,
      handler, input, ← ProgramBuilderSum2.eventFor_event]
  · exact ⟨rfl, trivial⟩

theorem fold3_leaf {E L PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 PP3 N3 M3 C3 Q3 : Type}
    (p1 : _root_.ProgramBuilder.Leaf PP1 N1 E M1 C1 L Q1)
    (p2 : _root_.ProgramBuilder.Leaf PP2 N2 E M2 C2 L Q2)
    (p3 : _root_.ProgramBuilder.Leaf PP3 N3 E M3 C3 L Q3) :
    Async.ProgramBuilderSum3.fold3 ⟨leaf p1, leaf p2, leaf p3⟩ =
      leaf (_root_.ProgramBuilderSum3.fold3 ⟨p1, p2, p3⟩) := by
  simp only [Async.ProgramBuilderSum3.fold3, _root_.ProgramBuilderSum3.fold3,
    leaf, Async.ProgramBuilder.Leaf.mk.injEq, true_and]
  constructor
  · funext codec node i
    simp only [Async.ProgramBuilderSum3.handle3,
      _root_.ProgramBuilderSum3.handle3,
      handler, input, ← ProgramBuilderSum3.eventFor_event]
  · exact ⟨rfl, trivial⟩

theorem JoinProgram.handleIter_event {Key Msg Node : Type} [DecidableEq Key]
    (choice : Finset Key → Key)
    (dec : _root_.Runtime.Message → Option (Key × Msg))
    (iter0 : List Key) (nodes : Dafny.Map Key Node)
    (evt : Async.Runtime.Event) :
    _root_.JoinProgram.handleIter choice dec iter0 nodes (event evt) =
      Async.JoinProgram.handleIter choice dec iter0 nodes evt := by
  cases evt <;> rfl

theorem JoinProgram.handleKey_embed
    {MParams Params Node Env Ctx LazySig Key Msg : Type} [DecidableEq Key]
    (prog : _root_.ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Key → MParams → Params)
    (sys : Async.Runtime.Procedures Env LazySig) (kctx : Key → Ctx)
    (evt : Async.Runtime.Event) (nodes0 nodes : Dafny.Map Key Node) (env : Env)
    (codec : Codec.Bytes (Key × Msg)) (iter : List Key) :
    _root_.JoinProgram.handleKey prog mparams pgen (procedures sys) kctx
        (event evt) nodes0 nodes env codec iter =
      Async.JoinProgram.handleKey (programT prog) mparams pgen sys kctx evt
        nodes0 nodes env codec iter := by
  rw [_root_.JoinProgram.handleKey_eq_impl, Async.JoinProgram.handleKey_eq_impl]
  induction iter generalizing nodes env with
  | nil => rfl
  | cons key rest ih =>
    simp
      only [_root_.JoinProgram.handleKeyImpl, Async.JoinProgram.handleKeyImpl,
      ← JoinProgram.eventFor_event]
    exact ih _ _

theorem foldNat_leaf {MPP PP N E M C L Q : Type} [DecidableEq MPP]
    [DecidableEq N] (pp0 : MPP) (pgen : Nat → MPP → PP)
    (l : _root_.ProgramBuilder.Leaf PP N E M C L Q) :
    Async.ProgramBuilder.foldNat ⟨pp0, pgen, leaf l⟩ =
      leaf (_root_.ProgramBuilder.foldNat ⟨pp0, pgen, l⟩) := by
  simp only [Async.ProgramBuilder.foldNat, _root_.ProgramBuilder.foldNat,
    leaf, Async.ProgramBuilder.Leaf.mk.injEq, true_and]
  constructor
  · funext codec node i
    simp only [Async.RestrictProgram.program, Async.RestrictProgram.handle,
      Async.RestrictProgram.input, Async.JoinProgram.compile,
      Async.JoinProgram.handle, Async.JoinProgram.handleHelper,
      _root_.RestrictProgram.program, _root_.RestrictProgram.handle,
      _root_.RestrictProgram.input, _root_.JoinProgram.compile,
      _root_.JoinProgram.handle, _root_.JoinProgram.handleHelper,
        handler, input,
      Async.ProgramQuery.identityContext, _root_.ProgramQuery.identityContext,
      JoinProgram.handleIter_event, JoinProgram.handleKey_embed]
    rfl
  · constructor
    · funext codec node i
      simp only [Async.ProgramBuilder.natInterface,
        _root_.ProgramBuilder.natInterface, interface, queryInput,
        JoinProgram.eventFor_event]
    · trivial

end Async.Embed
