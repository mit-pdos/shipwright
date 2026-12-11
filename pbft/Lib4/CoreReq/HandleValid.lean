import Lib4.CoreReq.Handler

open Runtime (NodeID Time Event Signature)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

theorem handleHelper_verify (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (input : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature)
    (vf : Verifier) :
    hh codec node { input with sys := { input.sys with verify := vf } } =
      hh codec node input := by
  have := handleHelper_sim (f := id) (r1 := input)
    (r2 := { input with sys := { input.sys with verify := vf } })
    ⟨⟨rfl, rfl, fun _ _ _ _ => rfl⟩, rfl, rfl, rfl⟩ codec node
  unfold hh
  rw [this]
  simp

theorem otherTxs_ok (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    TxsOk codec (otherTxs codec node rt) := by
  unfold otherTxs
  dsimp only
  split
  · exact unsigned_txsOk codec _ (allTxs_shape codec _ _)
  · intro tx htx; simp at htx

theorem handle_valid_enc (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (input : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature)
    {ρ : NodeID → Option NodeID} (h2 : NetSys ρ input.sys)
    (hρ : ∀ d, node.params.size ≤ d → ρ d = none) :
    TxEncodingValid codec (hh codec node { input with env := ∅ }).2 := by
  rcases input with ⟨sys, env, ictx, evt⟩
  have hE0 : TxEncodingValid codec ∅ := by
    intro tx htx; simp at htx
  rcases evt with _ | etime | ⟨m, s⟩
  · have h := (handle_other codec node ⟨sys, ∅, ictx, .interrupt⟩
      trivial h2).2
    rw [h]
    simpa using txsOk_encoded codec _ (txsOk_routed codec ρ _
      (otherTxs_ok codec node _))
  · have h := handle_timeout codec node ⟨sys, ∅, ictx, .timeout etime⟩
      trivial h2 hρ
    dsimp only at h
    by_cases hi : Idle node ictx
    · simp only [hi, ↓reduceIte] at h
      rw [h]; exact hE0
    · simp only [hi, ↓reduceIte] at h
      rw [h]
      simpa using txsOk_encoded codec _ (txsOk_routed codec ρ _
        (timeoutTxs_ok codec node ictx _))
  · have h := (handle_other codec node ⟨sys, ∅, ictx, .message m s⟩
      trivial h2).2
    rw [h]
    simpa using txsOk_encoded codec _ (txsOk_routed codec ρ _
      (otherTxs_ok codec node _))

theorem handle_valid_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (inputb : Runtime.Input Buffer CoreReqAPI.Context LazySignature)
    (ctx : CoreReqAPI.Context) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time) :
    ProofBuilder.ProgramHandleValidAt CoreReqImplementation.program
      CoreReqImplementation.interface crypto codec Eq Eq node inputb ctx
        honest signed time := by
  set dir := node.params.dir with hdir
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
  have hρ : ∀ d, node.params.size ≤ d → below dir.size d = none :=
    fun d hd => below_ge hd
  rcases inputb with ⟨sys0, env, ictx, evt⟩
  have k2 := handle_valid_enc codec node ⟨idOf dir sys, ∅, ictx, evt⟩ hns hρ
  have L : ∀ (s : NodeRuntime.Procedures Buffer LazySignature)
      (e : Buffer) (c : CoreReqAPI.Context), s.transmit = sys.transmit →
      CoreReqImplementation.handleHelper codec node
          { sys := s, env := e, ctx := c, evt := evt } =
        Prod.map id (fun x => e ∪ lift dir x)
          (hh codec node { sys := idOf dir s, env := ∅, ctx := c, evt := evt }) :=
    fun s e c hs => handleHelper_lift codec node dir s e c evt (hT s hs)
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · show CoreReqImplementation.handleHelper codec node
        { sys := sys, env := env, ctx := ictx, evt := evt } =
      ((CoreReqImplementation.handleHelper codec node
        { sys := sys, env := ∅, ctx := ictx, evt := evt }).1,
        env ∪ (CoreReqImplementation.handleHelper codec node
        { sys := sys, env := ∅, ctx := ictx, evt := evt }).2)
    rw [L sys env ictx rfl, L sys ∅ ictx rfl]
    simp only [Finset.empty_union]
    rfl
  · show ProofBuilder.TransmissionEncodingValidBuffer codec
      (CoreReqImplementation.handleHelper codec node
        { sys := sys, env := ∅, ctx := ictx, evt := evt }).2
    rw [L sys ∅ ictx rfl]
    simpa using lift_valid codec dir _ k2
  · show CoreReqImplementation.handleHelper codec node
        { sys := sys, env := env, ctx := ictx, evt := evt } =
      CoreReqImplementation.handleHelper codec node
        { sys := { sys with verify := vf }, env := env, ctx := ictx,
          evt := evt }
    rw [L sys env ictx rfl, L { sys with verify := vf } env ictx rfl]
    exact congrArg _ (handleHelper_verify codec node
      ⟨idOf dir sys, ∅, ictx, evt⟩ vf).symm
  · intro hc
    show CoreReqImplementation.handleHelper codec node
        { sys := sys, env := env, ctx := ictx, evt := evt } =
      CoreReqImplementation.handleHelper codec node
        { sys := sys, env := env, ctx := ctx, evt := evt }
    have hc' : ictx = ctx := hc
    rw [hc']

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) :
    ProofBuilder.ProgramHandleValid CoreReqImplementation.program
      CoreReqImplementation.interface crypto codec Eq Eq := by
  intro node inputb ctx honest signed time
  exact handle_valid_at crypto codec node inputb ctx honest signed time

end CoreReqRemoveNetwork
