import Lib4.CoreReq.HandleValid
import Lib4.CoreReq.Settle

open Runtime (NodeID Time Event Signature)
open NodeRuntime (Verifier)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

section SimD
open CoreReqImplementation

variable {E1 E2 L : Type} {f : E1 → E2}
  {r1 : NodeRuntime.Input E1 CoreReqAPI.Context L}
  {r2 : NodeRuntime.Input E2 CoreReqAPI.Context L}

theorem admitD_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (d : NodeD) : admitD codec d r2 = admitD codec d r1 := by
  simp only [admitD, h.sys.clock, h.ctx, h.evt, admit_sim h]

theorem learnD_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (d : NodeD) (now : Time) : learnD codec d r2 now = learnD codec d r1 now := by
  simp only [learnD, h.evt, learn_sim h]

theorem handleHelperD_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (d : NodeD) :
    handleHelperD codec d r2 = Prod.map id f (handleHelperD codec d r1) := by
  have hs := handleHelper_sim h codec (settle d)
  unfold handleHelperD
  rw [h.evt]
  split
  · rw [hs]; rfl
  · simp (maxSteps := 4000000) only [h.ctx, h.env, h.sys.clock,
      admitD_sim h, learnD_sim h, Prod.map_apply, id_eq, gossip_sim h.sys, ite_sim f]

end SimD

theorem handleHelperD_lift (codec : Codec.Bytes Message)
    (d : CoreReqImplementation.NodeD) (dir : Runtime.Directory.Indexed)
    (s : NodeRuntime.Procedures Buffer LazySignature) (env : Buffer)
    (ctx : CoreReqAPI.Context) (evt : Event)
    (hT : ∀ e i m sg, s.transmit e i m sg = EnumeratedNetwork.nodeTransmit dir e i m sg) :
    CoreReqImplementation.handleHelperD codec d
        { sys := s, env := env, ctx := ctx, evt := evt } =
      Prod.map id (fun e => env ∪ lift dir e)
        (CoreReqImplementation.handleHelperD codec d
          { sys := idOf dir s, env := ∅, ctx := ctx, evt := evt }) :=
  handleHelperD_sim (f := fun e => env ∪ lift dir e)
    (r1 := { sys := idOf dir s, env := ∅, ctx := ctx, evt := evt })
    (r2 := { sys := s, env := env, ctx := ctx, evt := evt })
    ⟨sysSim_lift dir env s hT, by simp, rfl, rfl⟩ codec d

theorem handleHelperD_verify (codec : Codec.Bytes Message)
    (d : CoreReqImplementation.NodeD)
    (input : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature)
    (vf : Verifier) :
    CoreReqImplementation.handleHelperD codec d
        { input with sys := { input.sys with verify := vf } } =
      CoreReqImplementation.handleHelperD codec d input := by
  have := handleHelperD_sim (f := id) (r1 := input)
    (r2 := { input with sys := { input.sys with verify := vf } })
    ⟨⟨rfl, rfl, fun _ _ _ _ => rfl⟩, rfl, rfl, rfl⟩ codec d
  rw [this]
  simp

theorem handle_valid_atD {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (d : CoreReqImplementation.NodeD)
    (inputb : Runtime.Input Buffer CoreReqAPI.Context LazySignature)
    (ctx : CoreReqAPI.Context) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time) :
    ProofBuilder.ProgramHandleValidAt
      (ProofBuilder.networkProgram CoreReqImplementation.leaf)
      CoreReqImplementation.interfaceD crypto codec Eq Eq d inputb ctx
        honest signed time := by
  set dir := d.core.params.dir with hdir
  set vf := dir.verifier (EnumeratedNetwork.verifyKey crypto honest
      (ProofBuilder.signedFilter codec signed)) with hvf
  set sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes dir
    with hsys
  have hT : ∀ (s : NodeRuntime.Procedures Buffer LazySignature),
      s.transmit = sys.transmit → ∀ e i m sg,
        s.transmit e i m sg = EnumeratedNetwork.nodeTransmit dir e i m sg := by
    intro s hs e i m sg
    rw [hs, hsys, Runtime.Procedures.atNodes_transmit]
    simp only [EnumeratedNetwork.procedures, EnumeratedNetwork.transmitter_transmit]
  have hns : NetSys (below dir.size) (idOf dir sys) :=
    ⟨fun _ => rfl, idTransmit_routed _⟩
  have hρ : ∀ dd, (CoreReqImplementation.settle d).params.size ≤ dd →
      below dir.size dd = none := by
    intro dd hd
    rw [CoreReqSettle.settle_params] at hd
    exact below_ge hd
  rcases inputb with ⟨sys0, env, ictx, evt⟩
  have k2 := handle_valid_enc codec (CoreReqImplementation.settle d)
    ⟨idOf dir sys, ∅, ictx, evt⟩ hns hρ
  have k2' : TxEncodingValid codec (CoreReqImplementation.handleHelperD codec d
      { sys := idOf dir sys, env := ∅, ctx := ictx, evt := evt }).2 := by
    rw [(CoreReqSettle.handleHelperD_settle codec d _).1]
    exact k2
  have L : ∀ (s : NodeRuntime.Procedures Buffer LazySignature)
      (e : Buffer) (c : CoreReqAPI.Context), s.transmit = sys.transmit →
      CoreReqImplementation.handleHelperD codec d
          { sys := s, env := e, ctx := c, evt := evt } =
        Prod.map id (fun x => e ∪ lift dir x)
          (CoreReqImplementation.handleHelperD codec d
            { sys := idOf dir s, env := ∅, ctx := c, evt := evt }) :=
    fun s e c hs => handleHelperD_lift codec d dir s e c evt (hT s hs)
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · show CoreReqImplementation.handleHelperD codec d
        { sys := sys, env := env, ctx := ictx, evt := evt } =
      ((CoreReqImplementation.handleHelperD codec d
        { sys := sys, env := ∅, ctx := ictx, evt := evt }).1,
        env ∪ (CoreReqImplementation.handleHelperD codec d
        { sys := sys, env := ∅, ctx := ictx, evt := evt }).2)
    rw [L sys env ictx rfl, L sys ∅ ictx rfl]
    simp only [Finset.empty_union]
    rfl
  · show ProofBuilder.TransmissionEncodingValidBuffer codec
      (CoreReqImplementation.handleHelperD codec d
        { sys := sys, env := ∅, ctx := ictx, evt := evt }).2
    rw [L sys ∅ ictx rfl]
    simpa using lift_valid codec dir _ k2'
  · show CoreReqImplementation.handleHelperD codec d
        { sys := sys, env := env, ctx := ictx, evt := evt } =
      CoreReqImplementation.handleHelperD codec d
        { sys := { sys with verify := vf }, env := env, ctx := ictx,
          evt := evt }
    rw [L sys env ictx rfl, L { sys with verify := vf } env ictx rfl]
    exact congrArg _ (handleHelperD_verify codec d
      ⟨idOf dir sys, ∅, ictx, evt⟩ vf).symm
  · intro hc
    show CoreReqImplementation.handleHelperD codec d
        { sys := sys, env := env, ctx := ictx, evt := evt } =
      CoreReqImplementation.handleHelperD codec d
        { sys := sys, env := env, ctx := ctx, evt := evt }
    have hc' : ictx = ctx := hc
    rw [hc']

theorem programHandleValidD {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) :
    ProofBuilder.ProgramHandleValid
      (ProofBuilder.networkProgram CoreReqImplementation.leaf)
      CoreReqImplementation.interfaceD crypto codec Eq Eq := by
  intro d inputb ctx honest signed time
  exact handle_valid_atD crypto codec d inputb ctx honest signed time

end CoreReqRemoveNetwork
