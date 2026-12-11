import Framework.Netaux.AbstractNetwork
import Framework.Netaux.NetworkSimplification
import Framework.Network

open Runtime (Time)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)

namespace NetworkAbstraction

open Classical in
noncomputable def filterTransition {Node Ctx Nonce : Type}
    (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Ctx Nonce) : EnumeratedNetwork.Transition Ctx Nonce :=
  if ¬ EnumeratedNetwork.TickOk st.sched st.nodes.length ∧ tr = .global .tick then
    .global .noop
  else
    tr

abbrev AbstractRefinementAt (Node Ctx Nonce AS AT AF P : Type) :=
  SimpleInductive.Refinement (EnumeratedNetwork.State Node) (EnumeratedNetwork.Transition Ctx Nonce)
  EnumeratedNetwork.Task
  AS
  AT
  AF
  P

abbrev AbstractRefinement (Node Msg Ctx Nonce AS AT AF P : Type) :=
  Codec.Bytes Msg → AbstractRefinementAt Node Ctx Nonce AS AT AF P

abbrev RefinementT (Node Ctx Nonce AS AT AF P : Type) :=
  SimpleInductive.Refinement (EnumeratedNetwork.State Node) (EnumeratedNetwork.Transition Ctx Nonce)
  EnumeratedNetwork.Task
  (AbstractNetwork.State Node AS)
  (AbstractNetwork.Transition Ctx Nonce AT)
  AF
  P

def interpretState {N AS : Type} (ref : EnumeratedNetwork.State N → AS)
    (st : EnumeratedNetwork.State N) : AbstractNetwork.State N AS :=
  { base := st, abs := ref st }

noncomputable def interpretTransition {N C NN AT : Type}
    (rtr : EnumeratedNetwork.State N → EnumeratedNetwork.Transition C NN → AT)
    (st : EnumeratedNetwork.State N) (tr : EnumeratedNetwork.Transition C NN) :
    AbstractNetwork.Transition C NN AT :=
  let atr := filterTransition st tr
  { base := atr, abs := rtr st tr }

def abstractCond {N C NN AS AT AF P : Type}
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (ref : AbstractRefinementAt N C NN AS AT AF P) :
    EnumeratedNetwork.State N → EnumeratedNetwork.Transition C NN → Prop :=
  fun st tr => cond (ref.st st) (interpretTransition ref.tr st tr)

def CrossInvarPreservedAt {N C NN AS AT : Type}
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (handle : EnumeratedNetwork.Handler N C NN)
    (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (xinvar : EnumeratedNetwork.State N → AS → Prop) (st : EnumeratedNetwork.State N → AS)
    (tr : EnumeratedNetwork.State N → EnumeratedNetwork.Transition C NN → AT)
    (cst : EnumeratedNetwork.State N) (ctr : EnumeratedNetwork.Transition C NN) : Prop :=
  let ast := interpretState st cst
  let atr := interpretTransition tr cst ctr
  let astx := next ast.abs atr
  let ast' := AbstractNetwork.nextHelper crypto addr handle astx ast atr
  xinvar ast'.base ast'.abs

def CrossInvarPreserved {N C NN AS AT : Type} (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler N C NN)
    (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (xinvar : EnumeratedNetwork.State N → AS → Prop)
    (st : EnumeratedNetwork.State N → AS)
    (tr : EnumeratedNetwork.State N → EnumeratedNetwork.Transition C NN → AT)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (cst : EnumeratedNetwork.State N) : Prop :=
  ∀ ctr, cond (st cst) (interpretTransition tr cst ctr) →
    CrossInvarPreservedAt crypto addr handle next xinvar st tr cst ctr

def Invar {N C NN AS AT : Type} (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler N C NN)
    (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (xinvar : EnumeratedNetwork.State N → AS → Prop) (st : EnumeratedNetwork.State N → AS)
    (tr : EnumeratedNetwork.State N → EnumeratedNetwork.Transition C NN → AT)
    (invar : EnumeratedNetwork.State N → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (cst : EnumeratedNetwork.State N) : Prop :=
  invar cst ∧
  xinvar cst (st cst) ∧
  CrossInvarPreserved crypto addr handle next xinvar st tr cond cst

noncomputable def refinement {N C NN AS AT AF P : Type}
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler N C NN)
    (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (xinvar : EnumeratedNetwork.State N → AS → Prop)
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
    (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (st : EnumeratedNetwork.State N) (ast : AS) : Prop :=
  xinvar codec st ast

def Refines {PP N M C NN AS AT AF P : Type} (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes M) (params : List (Option PP))
    (ref : AbstractRefinementAt N C NN AS AT AF P)
    (prog : Program PP N M C)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop) : Prop :=
  let eprog := ProgramCodec.program prog codec
  let exinvar := EncodeCrossInvar codec xinvar
  let ref0 := ref
  let ref := refinement crypto addr eprog.handle (spec codec).next exinvar ref cond
  let cspec := SimpleNetwork.spec eprog crypto addr params
  let inner : AbstractNetwork.Internal N M C NN :=
    { Binit := cspec.Init, handle := prog.handle }
  let aspec := AbstractNetwork.spec crypto addr spec xinvar inner codec
  SimpleInductive.Semirefines (SimpleInductive.withCond ref
    (abstractCond cond ref0)) cspec aspec

abbrev InnerRefinementT (Node Ctx Nonce AS AT AF P : Type) :=
  SimpleInductive.Refinement (EnumeratedNetwork.State Node) (EnumeratedNetwork.Transition Ctx Nonce)
  EnumeratedNetwork.Task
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
    SimpleInductive.Semirefinement (EnumeratedNetwork.State N) (EnumeratedNetwork.Transition C NN)
      EnumeratedNetwork.Task AS (AbstractNetwork.Transition C NN AT) AF P :=
  SimpleInductive.withCond (innerRefinement ref0) (abstractCond cond ref0)

def InvarOkInitAt {PP N M AS : Type} (codec : Codec.Bytes M)
    (params : List (Option PP)) (st : EnumeratedNetwork.State N → AS)
    (init : Runtime.Initializer PP N)
    (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (cst : EnumeratedNetwork.State N) : Prop :=
  EnumeratedNetwork.Init init params cst ∧
  EnumeratedNetwork.InitSched params.length cst.sched
  →
  xinvar codec cst (st cst)

def InvarOkInit {PP N M NN AS : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M)
    (params : List (Option PP)) (st : EnumeratedNetwork.State N → AS)
    (init : Runtime.Initializer PP N)
    (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop) : Prop :=
  ∀ cst, InvarOkInitAt codec params st init xinvar cst

def InvarOkNextAt {N M C NN AS AT : Type} (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes M) (st : EnumeratedNetwork.State N → AS)
    (tr : EnumeratedNetwork.State N → EnumeratedNetwork.Transition C NN → AT)
    (invar : EnumeratedNetwork.State N → Prop)
    (anext : AS → AbstractNetwork.Transition C NN AT → AS)
    (handle : EnumeratedNetwork.Handler N C NN)
    (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (cst : EnumeratedNetwork.State N) (ctr : EnumeratedNetwork.Transition C NN) : Prop :=
  invar cst ∧
  xinvar codec cst (st cst) ∧
  cond (st cst) (interpretTransition tr cst ctr)
  →
  let ast := interpretState st cst
  let atr := interpretTransition tr cst ctr
  let astx := anext ast.abs atr
  let ast' := AbstractNetwork.nextHelper crypto addr handle astx ast atr
  xinvar codec ast'.base ast'.abs

def InvarOkNext {N M C NN AS AT : Type} (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes M) (st : EnumeratedNetwork.State N → AS)
    (tr : EnumeratedNetwork.State N → EnumeratedNetwork.Transition C NN → AT)
    (invar : EnumeratedNetwork.State N → Prop)
    (anext : AS → AbstractNetwork.Transition C NN AT → AS)
    (handle : EnumeratedNetwork.Handler N C NN)
    (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop) : Prop :=
  ∀ cst ctr, InvarOkNextAt crypto addr codec st tr invar anext handle xinvar cond
    cst ctr

def ValidEncoding {M : Type} (codec : Codec.Bytes M) (data : EnumeratedNetwork.Message) :
    Prop :=
  ∃ msg, codec.enc msg = data

def TransmissionEncodingValidBuffer {M : Type} (codec : Codec.Bytes M)
    (buf : Buffer) : Prop :=
  ∀ tx ∈ buf, ValidEncoding codec tx.msg ∧
    ∀ i : Nat, ∀ h : i < tx.sigs.length, ValidEncoding codec tx.sigs[i]

def signedFilter {M : Type} (codec : Codec.Bytes M)
    (signed : Finset EnumeratedNetwork.Envelope) : Finset EnumeratedNetwork.Envelope :=
  (signed.filter (fun env => (codec.dec env.msg).isSome)).image (fun env =>
    EnumeratedNetwork.Envelope.mk env.src env.msg)

def ProgramHandleValidAt {N C NN M : Type}
    (handle : Runtime.Handler N Buffer C LazySignature)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (eqv : C → C → Prop)
    (node : N) (inputb : Runtime.Input Buffer C LazySignature)
    (ctx : C) (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) : Prop :=
  let sys := EnumeratedNetwork.procedures crypto honest signed time
  let input := { inputb with sys := sys }
  let input0 := { input with env := ∅ }
  let sysv :=
    { sys with verify := EnumeratedNetwork.verifyKey crypto honest
                (signedFilter codec signed) }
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
  ∀ node input ctx honest signed time,
    ProgramHandleValidAt handle crypto codec eqv node input ctx
      honest signed time

def SoundnessConditions {PP N M C NN AS AT AF P : Type}
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes M) (eqv : C → C → Prop) (params : List (Option PP))
    (ref : AbstractRefinement N M C NN AS AT AF P)
    (prog : Program PP N M C)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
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
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes M) (eqv : C → C → Prop) (params : List (Option PP))
    (ref : AbstractRefinement N M C NN AS AT AF P)
    (prog : Program PP N M C)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop) : Prop :=
  SoundnessConditions crypto addr codec eqv params ref prog spec xinvar cond

end NetworkAbstraction

namespace KeyedNetworkAbstraction

open Classical in
noncomputable def filterTransition {Node Ctx Nonce : Type}
    (dir : Runtime.Directory) (st : Network.State Node)
    (tr : Network.Transition Ctx Nonce) :
    Network.Transition Ctx Nonce :=
  if ¬ Network.TickOk st.sched dir ∧ tr = .global .tick then
    .global .noop
  else
    tr

end KeyedNetworkAbstraction
