import Lib4.Pbft3.RSMMain
import Framework.Memo

namespace RSMRootFused

open Memo in
def origStepM {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    ((NF × (NL × NX)) × E) × ReplicationServiceAPI.Query Operation Result :=
  let evt := input.evt
  let sysq : ProgramQuery.Cryptography L :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let sysS := ZeroExtensionProgram.filterSys F input.sys
  let sysqS : ProgramQuery.Cryptography _ :=
    { sign := sysS.sign, verify := sysS.verify, hash := sysS.hash }
  let cF := SumCodec2Example.codec1 codec
  let cR := SumCodec2Example.codec2 codec
  let c1 := SumCodec2Example.codec1 cR
  let c2 := SumCodec2Example.codec2 cR
  let eF := ProgramBuilderSum2Example.eventFor codec.dec 1 evt
  let eR := ProgramBuilderSum2Example.eventFor codec.dec 2 evt
  let e1 := ProgramBuilderSum2Example.eventFor cR.dec 1 eR
  let e2 := ProgramBuilderSum2Example.eventFor cR.dec 2 eR
  let qF := cached (.childQuery [0]) (fep.iface cF node.1 { sys := sysq, evt := evt })
  let qL := cached (.childQuery [1, 0])
    (lmce.iface c1 node.2.1 { sys := sysqS, evt := evt })
  let qV := cached (.named "view") (ReplicatedLogServiceImplementation.viewQuery c1 evt qL)
  let qX := cached (.childQuery [1, 1]) (xcp.iface c2 node.2.2 { sys := sysqS, evt := evt })
  let d := cached .decision
    (ReplicatedLogServiceImplementation.stepDecision c1 evt qV qF.checkRequest)
  let q2 : RSMRootFused.Query2F Result :=
    { first := qF, second := { first := lsQuery wf c1 evt qV d, second := qX } }
  let ctxR := RSMRootFused.contextS opcodec codec evt q2 input.ctx
  let rF := fep.handle cF node.1
    { sys := input.sys, env := input.env, ctx := ctxR.first, evt := eF }
  let qL1 := lmce.iface c1 node.2.1 { sys := sysqS, evt := e1 }
  let v1 := ReplicatedLogServiceImplementation.viewQuery c1 e1 qL1
  let p := cachedP (.named "childAtJoin")
    (childQuery lmce codec node.2.1 sysqS evt qF.checkRequest qL qV d)
    (qL1, v1, ReplicatedLogServiceImplementation.stepDecision c1 e1 v1
      ctxR.second.first.checkRequest)
    (childQuery_eq lmce codec node.2.1 sysqS evt qF.checkRequest).symm
  let ctxL := splitJ c1 e1 p.1
    (ReplicatedLogServiceImplementation.contextHelperWith wf c1 e1 p.2.1
      ctxR.second.first p.2.2)
  let r1 := lmce.handle c1 node.2.1
    { sys := sysS, env := rF.2, ctx := ctxL, evt := e1 }
  let r2 := xcp.handle c2 node.2.2
    { sys := sysS, env := r1.2, ctx := ctxR.second.second, evt := e2 }
  (((rF.1, (r1.1, r2.1)), r2.2), RSMImplementation.interface rcodec codec evt
    ⟨q2.first, some (ReplicaImplementation.interface
      (SumCodec2Example.codec2 codec) evt q2.second)⟩)

theorem origStepM_eq {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    origStepM fep lmce xcp wf opcodec rcodec F codec node input =
      origStepQ fep lmce xcp wf opcodec rcodec F codec node input := by
  simp only [origStepM, origStepQ, Memo.cached, Memo.cachedP, contextJ_eq]
  rfl

derive_erased origStepE from origStepM

theorem origStepE_eq {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    origStepE fep lmce xcp wf opcodec rcodec F codec node input =
      fusedStepQ fep lmce xcp wf opcodec rcodec F codec node input := by
  rw [← origStepE.eq, origStepM_eq, fusedStepQ_eq]

example {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) :
    origStepE fep lmce xcp wf opcodec rcodec F codec =
      fusedStepQ fep lmce xcp wf opcodec rcodec F codec := rfl

end RSMRootFused
