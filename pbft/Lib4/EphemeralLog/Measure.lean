import Lib4.EphemeralLog.Step

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralLogRestriction

noncomputable def nodeOf {P : Type} (st : State P) (dest : NodeID) :
    Option AbstractEphemeralLog.Node :=
  if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
    some (interpretNodeAt st.nodes[dest]!.get!)
  else
    none

def AboutToCommit {P : Type} (atask : AbstractEphemeralLog.Task)
    (st : State P) : Prop :=
  st.stable ∧
  (nodeOf st atask.dest).isSome ∧
  (nodeOf st atask.dest).get!.ccert.isNone ∧
  (entrySend st.extra).isSome ∧
  (entrySend st.extra).get!.2.isSome ∧
  (entryDeadline st.extra).isSome ∧
  EntryStable st.extra

noncomputable def measure_ {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractEphemeralLog.Task) (st : State P) :
    (Nat × Nat) × ProofBuilder.AbstractTask Task :=
  if ¬ st.stable then
    ((2, 0), ProofBuilder.AbstractTask.stabilizeF)
  else if AboutToCommit atask st then
    ((1, 0), ProofBuilder.AbstractTask.extraF
        (theEntry, { dest := atask.dest }))
  else
    ((0, 0), ProofBuilder.AbstractTask.tickF)

def EntriesInState {P : Type} (extra : ExtraState P) : Prop :=
  ∀ num : SeqNum, Dafny.IMap.Mem extra num

def EntriesInNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (num : SeqNum),
    id < nodes.length ∧ nodes[id]!.isSome → Dafny.IMap.Mem nodes[id]!.get! num

def EntriesUniformParams {P : Type} (extra : ExtraState P) : Prop :=
  ∀ num : SeqNum,
    match extra num, extra theEntry with
    | some e, some e0 => e.params = e0.params
    | _, _ => True

def InvarAt {P : Type} (st : State P) : Prop :=
  EntriesInState st.extra ∧
  EntriesInNodes st.nodes ∧
  EntriesUniformParams st.extra

def PrepareCertifiedAt {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (num : SeqNum) : Prop :=
  (id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
    Dafny.IMap.Mem st.nodes[id]!.get! num ∧
    (st.nodes[id]!.get! num).get!.pcert.isSome)
  →
  let pc := (st.nodes[id]!.get! num).get!.pcert.get!
  interpretCertValue pcall0 codec (interpretPrivate st) pc.1 = some pc.2

def PreparesCertified {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M))
    (st : State P) : Prop :=
  ∀ (id : NodeID) (num : SeqNum), PrepareCertifiedAt pcall0 codec st id num

def EntriesIntact {P : Type} (st : State P) : Prop :=
  ∀ (id : NodeID) (num : SeqNum), id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
      Dafny.IMap.Mem st.nodes[id]!.get! num →
      ¬ (st.nodes[id]!.get! num).get!.retired

def Invar {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) : Prop :=
  InvarAt st ∧
  PreparesCertified pcall0 codec st ∧
  EntriesIntact st

noncomputable def refinement {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option EphemeralLogAPI.Parameters))
    (crypto : Cryptosystem Nonce) : Edge P (Message M) Nonce :=
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition pcall0 cparams,
    measure := measure_,
    Invar := Invar pcall0 }

noncomputable def proof {M P Nonce : Type} :
    ProofBuilder.Edge Nonce (Nat × Nat) (sig (PrePrivateCall M P) P (Message M))
    (AbstractEphemeralLog.sig
        (Codec.Bytes (Message M) → AbstractEphemeralLog.PrivateCall (Private P))
        (Private P) (Message M)) :=
  let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
    (Nonce := Nonce)

  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.Agree
            (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters))
          EphemeralLogImplementation.pp,
        vx :=
          ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec },
    aspec := AbstractEphemeralLog.proofSpec,
    apcall := interpretPrivateCall,
    prog := EphemeralLogImplementation.edge,
    cContextStep := ProofBuilder.treeOverNatContextStep spec
      AbstractEphemeralBroadcast.contextStep,
    aContextStep := AbstractEphemeralLog.contextStep }

end EphemeralLogRestriction
