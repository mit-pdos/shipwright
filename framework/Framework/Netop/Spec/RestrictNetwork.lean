import Framework.Netaux.NetworkAbstraction
import Framework.Progop.RestrictProgram
import Framework.Specop

open Runtime (Time)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)

namespace RestrictNetwork

abbrev RefinementAtT (N C NN AS AT AF AS2 AT2 AF2 P2 : Type) :=
  SimpleInductive.Refinement (AbstractNetwork.State N AS)
  (AbstractNetwork.Transition C NN AT)
  AF
  AS2
  AT2
  AF2
  P2

abbrev RefinementT (N M C NN AS AT AF AS2 AT2 AF2 P2 : Type) :=
  Codec.Bytes M → RefinementAtT N C NN AS AT AF AS2 AT2 AF2 P2

noncomputable def wrapTransition {N M Context NN Context0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument Context0
        LazySignature → Context)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : Context)
    (st : EnumeratedNetwork.State N) (tr : EnumeratedNetwork.Transition Context0 NN) :
    EnumeratedNetwork.Transition Context NN :=
  match tr with
  | .global g => .global g
  | .local_ dest trctx l =>
    if h : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true then
      let node := st.nodes[dest]!.get h.2
      let evt := EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ dest trctx l)
      let honest := EnumeratedNetwork.honestNodes st.nodes
      let time := if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
      let sys := EnumeratedNetwork.procedures crypto honest st.sched.signed time
      let csys : ProgramQuery.Cryptography LazySignature :=
        { sign := sys.sign, verify := sys.verify, hash := sys.hash }
      let arg : ProgramQuery.Argument Context0 LazySignature :=
        { sys := csys, ctx := trctx, evt := evt }
      let ctx := fn codec node arg
      match l with
      | .interrupt => .local_ dest ctx .interrupt
      | .timeout time => .local_ dest ctx (.timeout time)
      | .message created src msg presigs =>
        .local_ dest ctx (.message created src msg presigs)
    else
      match l with
      | .interrupt => .local_ dest ctx0 .interrupt
      | .timeout time => .local_ dest ctx0 (.timeout time)
      | .message created src msg presigs =>
        .local_ dest ctx0 (.message created src msg presigs)

noncomputable def abstractTransition {Node Msg Ctx Nonce AS AT Ctx0 : Type}
    (fn : Codec.Bytes Msg → Node → ProgramQuery.Argument Ctx0
        LazySignature → Ctx) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Msg) (ctx0 : Ctx) (st : AbstractNetwork.State Node AS)
    (tr : AbstractNetwork.Transition Ctx0 Nonce AT) :
    AbstractNetwork.Transition Ctx Nonce AT :=
  let atr := wrapTransition fn crypto codec ctx0 st.base tr.base
  { base := atr, abs := tr.abs }

def ValidTransition {N M C NN AS AT C0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (xinvar : EnumeratedNetwork.State N → AS → Prop)
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes M) (ctx0 : C)
    (handle : EnumeratedNetwork.Handler N C0 NN) (st : AbstractNetwork.State N AS)
    (tr : AbstractNetwork.Transition C0 NN AT) : Prop :=
  let atr := abstractTransition fn crypto codec ctx0 st tr
  let ast := next st.abs atr
  let st' := AbstractNetwork.nextHelper crypto addr handle ast st tr
  xinvar st'.base st'.abs ∧
  (tr.base = .global .tick → EnumeratedNetwork.TickOk st.base.sched st.base.nodes.length)

noncomputable def abstractSpec {Node Msg Ctx Nonce AS AT AF Ctx0 : Type}
    (fn : Codec.Bytes Msg → Node → ProgramQuery.Argument Ctx0
        LazySignature → Ctx)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Msg) (ctx0 : Ctx)
    (spec : Codec.Bytes Msg → SimpleSpec.T AS
        (AbstractNetwork.Transition Ctx Nonce AT) AF)
    (xinvar : Codec.Bytes Msg → EnumeratedNetwork.State Node → AS → Prop)
    (inner : AbstractNetwork.Internal Node Msg Ctx Nonce) :
    SimpleSpec.T (AbstractNetwork.State Node AS)
    (AbstractNetwork.Transition Ctx0 Nonce AT) AF :=
  let base := AbstractNetwork.spec crypto addr spec xinvar inner codec
  SpecNext.spec (abstractTransition fn crypto codec ctx0) base

def semiInterpretState {N AS AS2 : Type}
    (ref : AbstractNetwork.State N AS → AS2) (st : AbstractNetwork.State N AS) :
    AbstractNetwork.State N AS2 :=
  { base := st.base, abs := ref st }

def semiInterpretTransition {N C NN AS AT AT2 : Type}
    (ref : AbstractNetwork.State N AS → AbstractNetwork.Transition
        C NN AT → AT2) (st : AbstractNetwork.State N AS)
    (tr : AbstractNetwork.Transition C NN AT) :
    AbstractNetwork.Transition C NN AT2 :=
  { base := tr.base, abs := ref st tr }

def abstractSemirefinement {N NN AS AT AF C0 AS2 AT2 AF2 P2 : Type}
    (trok : AbstractNetwork.State N AS → AbstractNetwork.Transition C0 NN AT →
        Prop) (ref2 : RefinementAtT N C0 NN AS AT AF AS2 AT2 AF2 P2) :
    SimpleInductive.Semirefinement (AbstractNetwork.State N AS)
      (AbstractNetwork.Transition C0 NN AT) AF AS2
        (AbstractNetwork.Transition C0 NN AT2) AF2 P2 :=
  { Cond := trok,
    Less := ref2.Less,
    st := ref2.st,
    tr := semiInterpretTransition ref2.tr,
    measure := ref2.measure,
    Invar := ref2.Invar }

def UpgradeCrossInvarInitAt {N AS AS2 : Type}
    (ref : AbstractNetwork.State N AS → AS2)
    (init : AbstractNetwork.State N AS → Prop)
    (xinvar2 : EnumeratedNetwork.State N → AS2 → Prop)
    (st : AbstractNetwork.State N AS) : Prop :=
  init st
  →
  xinvar2 st.base (ref st)

def UpgradeCrossInvarInit {N AS AS2 : Type}
    (ref : AbstractNetwork.State N AS → AS2)
    (init : AbstractNetwork.State N AS → Prop)
    (xinvar2 : EnumeratedNetwork.State N → AS2 → Prop) : Prop :=
  ∀ st, UpgradeCrossInvarInitAt ref init xinvar2 st

def UpgradeCrossInvarNextAt {N M C NN AS AT C0 AS2 AT2 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (ctx0 : C) (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (next2 : AS2 → AbstractNetwork.Transition C0 NN AT2 → AS2)
    (xinvar : EnumeratedNetwork.State N → AS → Prop)
    (xinvar2 : EnumeratedNetwork.State N → AS2 → Prop)
    (rst : AbstractNetwork.State N AS → AS2)
    (rtr : AbstractNetwork.State N AS → AbstractNetwork.Transition C0 NN AT →
        AT2) (rinvar : AbstractNetwork.State N AS → Prop)
    (cond2 : AS2 → AbstractNetwork.Transition C0 NN AT2 → Prop)
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes M)
    (handle2 : EnumeratedNetwork.Handler N C0 NN) (st : AbstractNetwork.State N AS)
    (tr : AbstractNetwork.Transition C0 NN AT) : Prop :=
  let ast := semiInterpretState rst st
  let atr := semiInterpretTransition rtr st tr
  let astx := next2 ast.abs atr
  let ast' := AbstractNetwork.nextHelper crypto addr handle2 astx ast atr
  xinvar2 st.base (rst st) ∧
  rinvar st ∧
  ValidTransition fn next xinvar crypto addr codec ctx0 handle2 st tr ∧
  cond2 (rst st) atr
  →
  xinvar2 ast'.base ast'.abs

def UpgradeCrossInvarNext {N M C NN AS AT C0 AS2 AT2 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (ctx0 : C) (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (next2 : AS2 → AbstractNetwork.Transition C0 NN AT2 → AS2)
    (xinvar : EnumeratedNetwork.State N → AS → Prop)
    (xinvar2 : EnumeratedNetwork.State N → AS2 → Prop)
    (rst : AbstractNetwork.State N AS → AS2)
    (rtr : AbstractNetwork.State N AS → AbstractNetwork.Transition C0 NN AT →
        AT2) (rinvar : AbstractNetwork.State N AS → Prop)
    (cond2 : AS2 → AbstractNetwork.Transition C0 NN AT2 → Prop)
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes M)
    (handle2 : EnumeratedNetwork.Handler N C0 NN) : Prop :=
  ∀ st tr, UpgradeCrossInvarNextAt fn ctx0 next next2 xinvar xinvar2 rst rtr
    rinvar cond2 crypto addr codec handle2 st tr

def ContextDischargeAt {N M C NN AS AT C0 AS2 AT2 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (cond2 : AS2 → AbstractNetwork.Transition C0 NN AT2 → Prop)
    (rst : AbstractNetwork.State N AS → AS2)
    (rtr : AbstractNetwork.State N AS → AbstractNetwork.Transition C0 NN AT →
        AT2) (rinvar : AbstractNetwork.State N AS → Prop)
    (st : AbstractNetwork.State N AS)
    (tr : AbstractNetwork.Transition C0 NN AT) : Prop :=
  rinvar st ∧ cond2 (rst st) (semiInterpretTransition rtr st tr) →
  cond st.abs (abstractTransition fn crypto codec ctx0 st tr)

def ContextDischarge {N M C NN AS AT C0 AS2 AT2 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (cond2 : AS2 → AbstractNetwork.Transition C0 NN AT2 → Prop)
    (rst : AbstractNetwork.State N AS → AS2)
    (rtr : AbstractNetwork.State N AS → AbstractNetwork.Transition C0 NN AT →
        AT2) (rinvar : AbstractNetwork.State N AS → Prop) : Prop :=
  ∀ st tr, ContextDischargeAt fn crypto codec ctx0 cond cond2 rst rtr rinvar
    st tr

noncomputable def systemEnv {C NN : Type} (crypto : Cryptosystem NN)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (input : Runtime.Input Buffer C LazySignature) :
    Runtime.Input Buffer C LazySignature :=
  { input with sys := EnumeratedNetwork.procedures crypto honest signed time }

noncomputable def ContextEquivalenceAt {N M C NN C0 : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (eqv : C → C → Prop)
    (node : N) (inputb : Runtime.Input Buffer C0 LazySignature)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) : Prop :=
  let input := systemEnv crypto honest signed time inputb
  let _sys : ProgramQuery.Cryptography LazySignature :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let sys1 :=
    { input.sys with verify := EnumeratedNetwork.verifyKey crypto honest signed }
  let sys2 := { input.sys with
    verify := EnumeratedNetwork.verifyKey crypto honest
                 (NetworkAbstraction.signedFilter codec signed) }
  let csys1 : ProgramQuery.Cryptography LazySignature :=
    { sign := sys1.sign, verify := sys1.verify, hash := sys1.hash }
  let csys2 : ProgramQuery.Cryptography LazySignature :=
    { sign := sys2.sign, verify := sys2.verify, hash := sys2.hash }
  let arg1 : ProgramQuery.Argument C0 LazySignature :=
    { sys := csys1, ctx := input.ctx, evt := input.evt }
  let arg2 : ProgramQuery.Argument C0 LazySignature :=
    { sys := csys2, ctx := input.ctx, evt := input.evt }
  (fn codec node arg1 = fn codec node arg2) ∨
  eqv (fn codec node arg1) (fn codec node arg2)

def ContextEquivalence {N M C NN C0 : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M)
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (eqv : C → C → Prop) : Prop :=
  ∀ node input honest signed time,
    ContextEquivalenceAt crypto codec fn eqv node input honest signed time

noncomputable def ContextEquivalencePreservedAt {N M C NN C0 : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (eqv1 : C → C → Prop) (eqv2 : C0 → C0 → Prop)
    (node : N) (inputb : Runtime.Input Buffer C0 LazySignature)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) (ctx : C0) : Prop :=
  let input := systemEnv crypto honest signed time inputb
  let sys : ProgramQuery.Cryptography LazySignature :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let arg1 : ProgramQuery.Argument C0 LazySignature :=
    { sys := sys, ctx := input.ctx, evt := input.evt }
  let arg2 : ProgramQuery.Argument C0 LazySignature :=
    { sys := sys, ctx := ctx, evt := input.evt }
  eqv2 input.ctx ctx
  →
  eqv1 (fn codec node arg1) (fn codec node arg2)

def ContextEquivalencePreserved {N M C NN C0 : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (eqv1 : C → C → Prop) (eqv2 : C0 → C0 → Prop) : Prop :=
  ∀ node input honest signed time ctx,
    ContextEquivalencePreservedAt crypto codec fn eqv1 eqv2 node input honest
      signed time ctx

noncomputable def SoundnessConditions
    {N M C NN AS AT AF C0 AS2 AT2 AF2 P2 : Type}
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes M) (ctx0 : C)
    (ref2 : RefinementT N M C0 NN AS AT AF AS2 AT2 AF2 P2)
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (eqv1 : C → C → Prop) (eqv2 : C0 → C0 → Prop)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (spec2 : Codec.Bytes M → SimpleSpec.T AS2
        (AbstractNetwork.Transition C0 NN AT2) AF2)
    (xinvar2 : Codec.Bytes M → EnumeratedNetwork.State N → AS2 → Prop)
    (inner : AbstractNetwork.Internal N M C NN)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (cond2 : AS2 → AbstractNetwork.Transition C0 NN AT2 → Prop) : Prop :=
  let handle := RestrictProgram.handle fn inner.handle codec
  let espec := spec codec
  let espec2 := spec2 codec
  let exinvar := NetworkAbstraction.EncodeCrossInvar codec xinvar
  let exinvar2 := NetworkAbstraction.EncodeCrossInvar codec xinvar2
  let eref2 := ref2 codec
  let trok := fun (st : AbstractNetwork.State N AS)
      (tr : AbstractNetwork.Transition C0 NN AT) =>
    ValidTransition fn espec.next exinvar crypto addr codec ctx0 handle st tr ∧
    cond2 (eref2.st st) (semiInterpretTransition eref2.tr st tr)
  let cspec := abstractSpec fn crypto addr codec ctx0 spec xinvar inner
  ContextEquivalence crypto codec fn eqv1 ∧
  ContextEquivalencePreserved crypto codec fn eqv1 eqv2 ∧
  SimpleInductive.Semirefines (abstractSemirefinement trok eref2) cspec
    (spec2 codec) ∧
  UpgradeCrossInvarInit eref2.st cspec.Init exinvar2 ∧
  UpgradeCrossInvarNext fn ctx0 espec.next espec2.next exinvar exinvar2
    eref2.st eref2.tr eref2.Invar cond2 crypto addr codec handle ∧
  ContextDischarge fn crypto codec ctx0 cond cond2 eref2.st eref2.tr eref2.Invar

end RestrictNetwork
