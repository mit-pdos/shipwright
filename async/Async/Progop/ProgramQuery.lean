import Framework.Codec
import Async.Runtime

open Async.Runtime (Event Verifier Signer Hasher Threshold)

namespace Async.ProgramQuery

structure Cryptography (LazySig : Type) where
  sign : Signer LazySig
  verify : Verifier
  hash : Hasher
  threshold : Threshold LazySig

structure Input (LazySignature : Type) where
  sys : Cryptography LazySignature
  evt : Event

abbrev Interface (Node Msg LazySig Res : Type) :=
  Codec.Bytes Msg → Node → Input LazySig → Res

structure Argument (Context0 LazySig : Type) where
  sys : Cryptography LazySig
  ctx : Context0
  evt : Event

abbrev TransparentInterface (Message Query1 Query2 : Type) :=
  Codec.Bytes Message → Event → Query1 → Query2

abbrev TransparentContext (Message Query1 Context1 Context2 : Type) :=
  Codec.Bytes Message → Event → Query1 → Context2 → Context1

@[specialize]
def instantiateContext {CNode Message Query1 Context1 Context2 LazySig : Type}
    (iface1 : Interface CNode Message LazySig Query1)
    (fn : TransparentContext Message Query1 Context1 Context2)
    (codec : Codec.Bytes Message) (node : CNode)
    (arg : Argument Context2 LazySig) : Context1 :=
  fn codec arg.evt (iface1 codec node { sys := arg.sys, evt := arg.evt })
      arg.ctx

@[specialize]
def instantiateInterface {CNode Message Query1 Query2 LazySig : Type}
    (iface1 : Interface CNode Message LazySig Query1)
    (iface2 : TransparentInterface Message Query1 Query2) :
    Interface CNode Message LazySig Query2 :=
  fun (codec : Codec.Bytes Message) (node : CNode) (input : Input LazySig) =>
    let qy := iface1 codec node input
    iface2 codec input.evt qy

def identityContext {Message CNode Context LazySig : Type}
    (_codec : Codec.Bytes Message) (_node : CNode)
    (arg : Argument Context LazySig) : Context :=
  arg.ctx

end Async.ProgramQuery
