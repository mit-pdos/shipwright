import Async.Netaux.AbstractNetwork
import Async.Netaux.NetworkSimplification
import Async.Netaux.NetworkLemmas
import Async.ProgramCodec
import Framework.Netaux.NetworkAbstraction

open Async.Network (Cryptosystem LazySignature Buffer)

namespace Async.NetworkAbstraction

export _root_.NetworkAbstraction (ValidEncoding signedFilter)

abbrev AbstractRefinementAt (Node Ctx Nonce AS AT AF P : Type) :=
  SimpleInductive.Refinement (Network.State Node) (Network.Transition Ctx Nonce)
  Network.Task
  AS
  AT
  AF
  P

abbrev AbstractRefinement (Node Msg Ctx Nonce AS AT AF P : Type) :=
  Codec.Bytes Msg → AbstractRefinementAt Node Ctx Nonce AS AT AF P

abbrev RefinementT (Node Ctx Nonce AS AT AF P : Type) :=
  SimpleInductive.Refinement (Network.State Node) (Network.Transition Ctx Nonce)
  Network.Task
  (AbstractNetwork.State Node AS)
  (AbstractNetwork.Transition Ctx Nonce AT)
  AF
  P

def interpretState {N AS : Type} (ref : Network.State N → AS)
    (st : Network.State N) : AbstractNetwork.State N AS :=
  { base := st, abs := ref st }

noncomputable def interpretTransition {N C NN AT : Type}
    (rtr : Network.State N → Network.Transition C NN → AT)
    (st : Network.State N) (tr : Network.Transition C NN) :
    AbstractNetwork.Transition C NN AT :=
  { base := tr, abs := rtr st tr }

def abstractCond {N C NN AS AT AF P : Type}
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (ref : AbstractRefinementAt N C NN AS AT AF P) :
    Network.State N → Network.Transition C NN → Prop :=
  fun st tr => cond (ref.st st) (interpretTransition ref.tr st tr)

def CrossInvarPreservedAt {N C NN AS AT : Type}
    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (handle : Network.Handler N C NN)
    (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (xinvar : Network.State N → AS → Prop) (st : Network.State N → AS)
    (tr : Network.State N → Network.Transition C NN → AT)
    (cst : Network.State N) (ctr : Network.Transition C NN) : Prop :=
  let ast := interpretState st cst
  let atr := interpretTransition tr cst ctr
  let astx := next ast.abs atr
  let ast' := AbstractNetwork.nextHelper crypto addr handle astx ast atr
  xinvar ast'.base ast'.abs

def CrossInvarPreserved {N C NN AS AT : Type} (crypto : Cryptosystem NN)
    (addr : Network.Addresses crypto.members) (handle : Network.Handler N C NN)
    (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (xinvar : Network.State N → AS → Prop)
    (st : Network.State N → AS)
    (tr : Network.State N → Network.Transition C NN → AT)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (cst : Network.State N) : Prop :=
  ∀ ctr, cond (st cst) (interpretTransition tr cst ctr) →
    CrossInvarPreservedAt crypto addr handle next xinvar st tr cst ctr

def Invar {N C NN AS AT : Type} (crypto : Cryptosystem NN)
    (addr : Network.Addresses crypto.members) (handle : Network.Handler N C NN)
    (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (xinvar : Network.State N → AS → Prop) (st : Network.State N → AS)
    (tr : Network.State N → Network.Transition C NN → AT)
    (invar : Network.State N → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (cst : Network.State N) : Prop :=
  invar cst ∧
  xinvar cst (st cst) ∧
  CrossInvarPreserved crypto addr handle next xinvar st tr cond cst

noncomputable def refinement {N C NN AS AT AF P : Type}
    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (handle : Network.Handler N C NN)
    (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (xinvar : Network.State N → AS → Prop)
    (ref : AbstractRefinementAt N C NN AS AT AF P)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop) :
      RefinementT N C NN AS AT AF P :=
  { Less := ref.Less,
    st := interpretState ref.st,
    tr := interpretTransition ref.tr,
    measure := ref.measure,
    Invar := Invar crypto addr handle next xinvar ref.st ref.tr ref.Invar cond }

abbrev Program (PP N M C : Type) :=
  ProgramCodec.ProgramT PP N Buffer M C LazySignature

def EncodeCrossInvar {M N AS : Type} (codec : Codec.Bytes M)
    (xinvar : Codec.Bytes M → Network.State N → AS → Prop)
    (st : Network.State N) (ast : AS) : Prop :=
  xinvar codec st ast

def Refines {PP N M C NN AS AT AF P : Type} (crypto : Cryptosystem NN)
    (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes M) (params : List (Option PP))
    (ref : AbstractRefinementAt N C NN AS AT AF P)
    (prog : Program PP N M C)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → Network.State N → AS → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop) : Prop :=
  let eprog := ProgramCodec.program prog codec
  let exinvar := EncodeCrossInvar codec xinvar
  let ref0 := ref
  let ref := refinement crypto addr eprog.handle (spec codec).next
    exinvar ref cond
  let cspec := SimpleNetwork.spec eprog crypto addr params
  let inner : AbstractNetwork.Internal N M C NN :=
    { Binit := cspec.Init, handle := prog.handle }
  let aspec := AbstractNetwork.spec crypto addr spec xinvar inner codec
  SimpleInductive.Semirefines (SimpleInductive.withCond ref
    (abstractCond cond ref0)) cspec aspec

abbrev InnerRefinementT (Node Ctx Nonce AS AT AF P : Type) :=
  SimpleInductive.Refinement (Network.State Node) (Network.Transition Ctx Nonce)
  Network.Task
  AS
  (AbstractNetwork.Transition Ctx Nonce AT)
  AF
  P

noncomputable def innerRefinement {N C NN AS AT AF P : Type}
    (ref0 : AbstractRefinementAt N C NN AS AT AF P) :
      InnerRefinementT N C NN AS AT AF P :=
  { Less := ref0.Less, st := ref0.st, tr := interpretTransition ref0.tr,
    measure := ref0.measure, Invar := ref0.Invar }

noncomputable def innerSemirefinement {N C NN AS AT AF P : Type}
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (ref0 : AbstractRefinementAt N C NN AS AT AF P) :
    SimpleInductive.Semirefinement (Network.State N) (Network.Transition C NN)
      Network.Task AS (AbstractNetwork.Transition C NN AT) AF P :=
  SimpleInductive.withCond (innerRefinement ref0) (abstractCond cond ref0)

def InvarOkInitAt {PP N M AS : Type} (codec : Codec.Bytes M)
    (params : List (Option PP)) (st : Network.State N → AS)
    (init : Runtime.Initializer PP N)
    (xinvar : Codec.Bytes M → Network.State N → AS → Prop)
    (cst : Network.State N) : Prop :=
  Network.Init init params cst ∧
  Network.InitSched params.length cst.sched
  →
  xinvar codec cst (st cst)

def InvarOkInit {PP N M NN AS : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M)
    (params : List (Option PP)) (st : Network.State N → AS)
    (init : Runtime.Initializer PP N)
    (xinvar : Codec.Bytes M → Network.State N → AS → Prop) : Prop :=
  ∀ cst, InvarOkInitAt codec params st init xinvar cst

def InvarOkNextAt {N M C NN AS AT : Type} (crypto : Cryptosystem NN)
    (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes M) (st : Network.State N → AS)
    (tr : Network.State N → Network.Transition C NN → AT)
    (invar : Network.State N → Prop)
    (anext : AS → AbstractNetwork.Transition C NN AT → AS)
    (handle : Network.Handler N C NN)
    (xinvar : Codec.Bytes M → Network.State N → AS → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (cst : Network.State N) (ctr : Network.Transition C NN) : Prop :=
  invar cst ∧
  xinvar codec cst (st cst) ∧
  cond (st cst) (interpretTransition tr cst ctr)
  →
  let ast := interpretState st cst
  let atr := interpretTransition tr cst ctr
  let astx := anext ast.abs atr
  let ast' := AbstractNetwork.nextHelper crypto addr handle astx ast atr
  xinvar codec ast'.base ast'.abs

def InvarOkNext {N M C NN AS AT : Type} (crypto : Cryptosystem NN)
    (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes M) (st : Network.State N → AS)
    (tr : Network.State N → Network.Transition C NN → AT)
    (invar : Network.State N → Prop)
    (anext : AS → AbstractNetwork.Transition C NN AT → AS)
    (handle : Network.Handler N C NN)
    (xinvar : Codec.Bytes M → Network.State N → AS → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop) : Prop :=
  ∀ cst ctr, InvarOkNextAt crypto addr codec st tr invar anext
    handle xinvar cond cst ctr

def TransmissionEncodingValidBuffer {M : Type} (codec : Codec.Bytes M)
    (buf : Buffer) : Prop :=
  ∀ tx ∈ buf, ValidEncoding codec tx.msg ∧
    ∀ i : Nat, ∀ h : i < tx.sigs.length, ValidEncoding codec tx.sigs[i].msg

def ProgramHandleValidAt {N C NN M : Type}
    (handle : Runtime.Handler N Buffer C LazySignature)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (eqv : C → C → Prop)
    (node : N) (inputb : Runtime.Input Buffer C LazySignature)
    (ctx : C) (honest : List Bool)
    (signed shared : Finset EnumeratedNetwork.Envelope) : Prop :=
  let sys := Network.procedures crypto honest signed shared
  let input := { inputb with sys := sys }
  let input0 := { input with env := ∅ }
  let sysv :=
    { sys with verify := Network.verifyKey crypto honest
                (signedFilter codec signed),
               threshold := (Network.procedures crypto honest signed
                (signedFilter codec shared)).threshold }
  let inputv := { input with sys := sysv }
  handle node input =
    ((handle node input0).1, input.env ∪ (handle node input0).2) ∧
  TransmissionEncodingValidBuffer codec (handle node input0).2 ∧
  (handle node input = handle node inputv) ∧
  (eqv input.ctx ctx → handle node input = handle node
      { input with ctx := ctx })

def ProgramHandleValid {N C NN M : Type}
    (handle : Runtime.Handler N Buffer C LazySignature)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (eqv : C → C → Prop) : Prop :=
  ∀ node input ctx honest signed shared,
    ProgramHandleValidAt handle crypto codec eqv node input ctx honest signed
      shared

def SoundnessConditions {PP N M C NN AS AT AF P : Type}
    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes M) (eqv : C → C → Prop) (params : List (Option PP))
    (ref : AbstractRefinement N M C NN AS AT AF P)
    (prog : Program PP N M C)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → Network.State N → AS → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop) : Prop :=
  let eref := ref codec
  let eprog := ProgramCodec.program (prog := prog) (codec := codec)
  SimpleInductive.Semirefines (innerSemirefinement cond eref)
    (SimpleNetwork.spec eprog crypto addr params) (spec codec) ∧
  InvarOkInit crypto codec params eref.st prog.init xinvar ∧
  InvarOkNext crypto addr codec eref.st eref.tr eref.Invar (spec codec).next
    eprog.handle xinvar cond ∧
  ProgramHandleValid eprog.handle crypto codec eqv

def SoundnessConditionsP {PP N M C NN AS AT AF P : Type}
    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes M) (eqv : C → C → Prop) (params : List (Option PP))
    (ref : AbstractRefinement N M C NN AS AT AF P)
    (prog : Program PP N M C)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → Network.State N → AS → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop) : Prop :=
  SoundnessConditions crypto addr codec eqv params ref prog spec xinvar cond

end Async.NetworkAbstraction
