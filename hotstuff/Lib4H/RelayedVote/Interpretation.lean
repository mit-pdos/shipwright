import Mathlib.Data.Finset.Prod
import Lib4H.RelayedVote.RelayedNetwork
import Lib4H.RelayedVote.Spec
import Lib4H.RelayedVote.Guards
import Framework.Link.AbstractProof

open Runtime (NodeID Time Event Signature)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace RelayedRemoveNetwork

noncomputable def systemInput {Nonce : Type}
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (inputb : Runtime.Input Buffer RelayedVoteAPI.Context LazySignature) :
    Runtime.Input Buffer RelayedVoteAPI.Context LazySignature :=
  let sys := EnumeratedNetwork.procedures crypto honest signed time
  { inputb with sys := sys }

section ProgramHandleValidHelpers
open RelayedVoteImplementation

theorem transmitAll_succ {Env LazySig : Type}
    (t : NodeRuntime.Transmitter Env LazySig) (e : Env)
    (msg : Runtime.Message) (sigs : List LazySig) (n : Nat) :
    RuntimeLibrary.transmitAll t e msg sigs (n + 1) =
      RuntimeLibrary.transmitAll t (t e n msg sigs) msg sigs n := by
  rw [RuntimeLibrary.transmitAll]; simp

def TransmitAdds (t : NodeRuntime.Transmitter Buffer LazySignature) : Prop :=
  ∀ buf i msg sigs, t buf i msg sigs = buf ∪ t ∅ i msg sigs

def TransmitSends (t : NodeRuntime.Transmitter Buffer LazySignature) : Prop :=
  ∀ i msg sigs (tx : EnumeratedNetwork.Transmission), tx ∈ t ∅ i msg sigs →
    tx.msg = msg ∧ tx.sigs = sigs

theorem transmitAll_union_of {t : NodeRuntime.Transmitter Buffer LazySignature}
    (ht : TransmitAdds t) (e : Buffer) (msg : Runtime.Message)
    (sigs : List LazySignature) (n : Nat) :
    RuntimeLibrary.transmitAll t e msg sigs n =
      e ∪ RuntimeLibrary.transmitAll t ∅ msg sigs n := by
  induction n generalizing e with
  | zero => simp [RuntimeLibrary.transmitAll]
  | succ n ih =>
    rw [transmitAll_succ, transmitAll_succ, ih, ih (t ∅ n msg sigs), ht e,
      Finset.union_assoc]

set_option maxHeartbeats 800000 in
theorem handleActive_env_vote (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (env : Buffer) (ctx : RelayedVoteAPI.Context) (emsg : Runtime.Message)
    (esigs : List Signature) (src : NodeID) (data : Runtime.Message)
    (proof : Option ProtocolDefinitions.ViewProof)
    (hm : codec.dec emsg = some (.vote src data proof))
    (ht : TransmitAdds sys.transmit) :
    handleActive codec node ⟨sys, env, ctx, .message emsg esigs⟩ =
      ((handleActive codec node ⟨sys, ∅, ctx, .message emsg esigs⟩).1, env ∪
          (handleActive codec node ⟨sys, ∅, ctx, .message emsg esigs⟩).2) := by
  rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
    simp only [handleActive, hm, hd] <;> refine Prod.ext ?_ ?_ <;>
    simp only [apply_ite Prod.fst, apply_ite Prod.snd, ite_self] <;>
    (try split_ifs) <;> (try simp only [ht env,
        Finset.union_empty]) <;> exact transmitAll_union_of ht _ _ _ _

theorem handleActive_env (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (env : Buffer) (ctx : RelayedVoteAPI.Context) (evt : Event)
    (ht : TransmitAdds sys.transmit) :
    handleActive codec node ⟨sys, env, ctx, evt⟩ =
      ((handleActive codec node ⟨sys, ∅, ctx, evt⟩).1,
        env ∪ (handleActive codec node ⟨sys, ∅, ctx, evt⟩).2) := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with ⟨proof, val, ocert⟩ | ⟨val, proof⟩ | _
    · simp only [handleActive, hc]; split_ifs <;> simp only [Finset.union_empty]
    · simp only [handleActive, hc]
      split_ifs <;> simp only [ht env,
        Finset.union_empty]
    · simp only [handleActive, hc, Finset.union_empty]
  · simp only [handleActive, Finset.union_empty]
  · rcases hm : codec.dec emsg with _ |
        (_ | ⟨src, data, proof⟩ | src | ⟨vd, vs, proof⟩)
    · simp only [handleActive, hm, Finset.union_empty]
    · simp only [handleActive, hm, Finset.union_empty]
    · exact handleActive_env_vote codec node sys env ctx emsg esigs src data
        proof hm ht
    · simp only [handleActive, hm]
      split
      · simp only [ht env]
      · split_ifs
        · simp only [ht env]
        · simp only [Finset.union_empty]
    · simp only [handleActive, hm]
      refine Prod.ext ?_ ?_ <;>
        simp only [apply_ite Prod.fst, apply_ite Prod.snd] <;>
        split_ifs <;> (try split) <;>
        (try simp only [ht env,
          Finset.union_empty]) <;>
        exact transmitAll_union_of ht _ _ _ _

theorem handleHelper_env (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (env : Buffer) (ctx : RelayedVoteAPI.Context) (evt : Event)
    (ht : TransmitAdds sys.transmit) :
    handleHelper codec node ⟨sys, env, ctx, evt⟩ =
      ((handleHelper codec node ⟨sys, ∅, ctx, evt⟩).1,
        env ∪ (handleHelper codec node ⟨sys, ∅, ctx, evt⟩).2) := by
  simp only [handleHelper]
  split_ifs
  · simp
  · exact handleActive_env codec node sys env ctx evt ht

theorem verifyCertificate_verify (codec : Codec.Bytes Message)
    (v v' : Verifier) (size : NodeID) (cert : Certificate)
    (hv : ∀ s d sig, (codec.dec d).isSome = true → v s d sig = v' s d sig) :
    verifyCertificate codec v size cert =
      verifyCertificate codec v' size cert := by
  by_cases hd : (codec.dec cert.votedata).isSome = true
  · have : asyncVerifyCertificateSigs codec v cert =
        asyncVerifyCertificateSigs codec v' cert := by
      simp only [asyncVerifyCertificateSigs]
      congr 1; funext i
      exact hv _ _ _ hd
    simp only [verifyCertificate, this]
  · simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hd
    simp only [verifyCertificate, hd]

theorem handleActive_verify (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (env : Buffer) (ctx : RelayedVoteAPI.Context) (evt : Event) (v : Verifier)
    (hv : ∀ s d sig, (codec.dec d).isSome = true →
        sys.verify s d sig = v s d sig) :
    handleActive codec node ⟨sys, env, ctx, evt⟩ =
      handleActive codec node ⟨{ sys with verify := v }, env, ctx, evt⟩ := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rfl
  · rfl
  · rcases hm : codec.dec emsg with _ |
        (_ | ⟨src, data, proof⟩ | _ | ⟨vd, vs, proof⟩)
    · simp only [handleActive, hm]
    · simp only [handleActive, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _)
      · simp only [handleActive, hm, hd]
      · simp only [handleActive, hm, hd, hv src data esigs[0]! (by simp [hd])]
      all_goals simp only [handleActive, hm, hd]
    · simp only [handleActive, hm]
    · simp only [handleActive, hm, certificateFromLeader,
        hv (leader node) emsg esigs[0]! (by simp [hm]),
        verifyCertificate_verify codec sys.verify v _ _ hv]

theorem handleHelper_verify (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (env : Buffer) (ctx : RelayedVoteAPI.Context) (evt : Event) (v : Verifier)
    (hv : ∀ s d sig, (codec.dec d).isSome = true →
        sys.verify s d sig = v s d sig) :
    handleHelper codec node ⟨sys, env, ctx, evt⟩ =
      handleHelper codec node ⟨{ sys with verify := v }, env, ctx, evt⟩ := by
  simp only [handleHelper]
  split_ifs
  · rfl
  · exact handleActive_verify codec node sys env ctx evt v hv

theorem mem_transmitAll_of {t : NodeRuntime.Transmitter Buffer LazySignature}
    (ht : TransmitAdds t) (hs : TransmitSends t) (e : Buffer)
    (msg : Runtime.Message) (sigs : List LazySignature) (n : Nat)
    (tx : EnumeratedNetwork.Transmission)
    (h : tx ∈ RuntimeLibrary.transmitAll t e msg sigs n) :
    tx ∈ e ∨ (tx.msg = msg ∧ tx.sigs = sigs) := by
  induction n generalizing e with
  | zero => simp [RuntimeLibrary.transmitAll] at h; exact Or.inl h
  | succ n ih =>
    rw [transmitAll_succ] at h
    rcases ih _ h with h | h
    · rw [ht, Finset.mem_union] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (hs _ _ _ _ h)
    · exact Or.inr h

private theorem valid_buffer_empty {M : Type} (codec : Codec.Bytes M) :
    ProofBuilder.TransmissionEncodingValidBuffer codec ∅ := by
  intro tx htx; simp at htx

private theorem valid_buffer_transmitAll_nosigs {M : Type}
    (codec : Codec.Bytes M) {t : NodeRuntime.Transmitter Buffer LazySignature}
    (ht : TransmitAdds t) (hst : TransmitSends t) (m : M) (n : Nat)
    (sigs : List LazySignature)
    (hs : ∀ s ∈ sigs, ∃ m', codec.enc m' = s) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (RuntimeLibrary.transmitAll t ∅ (codec.enc m) sigs n) := by
  intro tx htx
  rcases mem_transmitAll_of ht hst _ _ _ _ _ htx with h | ⟨hm, hsg⟩
  · simp at h
  · rw [hm, hsg]
    exact ⟨⟨_, rfl⟩, fun i hi => hs _ (List.getElem_mem hi)⟩

private theorem valid_buffer_transmit {M : Type} (codec : Codec.Bytes M)
    {t : NodeRuntime.Transmitter Buffer LazySignature} (hst : TransmitSends t)
    (dst : NodeID) (m : M) (sigs : List LazySignature)
    (hs : ∀ s ∈ sigs, ∃ m', codec.enc m' = s) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (t ∅ dst (codec.enc m) sigs) := by
  intro tx htx
  obtain ⟨hm, hsg⟩ := hst _ _ _ _ htx
  rw [hm, hsg]
  exact ⟨⟨_, rfl⟩, fun i hi => hs _ (List.getElem_mem hi)⟩

theorem handleActive_valid (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (ctx : RelayedVoteAPI.Context) (evt : Event)
    (ht : TransmitAdds sys.transmit) (hst : TransmitSends sys.transmit)
    (hs : sys.sign = EnumeratedNetwork.sign) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (handleActive codec node ⟨sys, ∅, ctx, evt⟩).2 := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [handleActive, hc, apply_ite Prod.snd, hs]
    · split_ifs <;> exact valid_buffer_empty codec
    · split_ifs
      · exact valid_buffer_empty codec
      · exact valid_buffer_transmit codec hst _ _ _ (by simp
          [EnumeratedNetwork.sign])
    · exact valid_buffer_empty codec
  · exact valid_buffer_empty codec
  · rcases hm : codec.dec emsg with _ |
        (_ | ⟨src, data, proof⟩ | src | ⟨vd, vs, proof⟩)
    · simp only [handleActive, hm]; exact valid_buffer_empty codec
    · simp only [handleActive, hm]; exact valid_buffer_empty codec
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, apply_ite Prod.snd, ite_self, hs] <;>
        (try split_ifs) <;>
        first
          | exact valid_buffer_empty codec
          | exact valid_buffer_transmit codec hst _ _ _ (by simp)
          | exact valid_buffer_transmitAll_nosigs codec ht hst _ _ _
              (by simp [EnumeratedNetwork.sign])
    · simp only [handleActive, hm]
      split
      · exact valid_buffer_transmit codec hst _ _ _
          (by split_ifs <;> simp [hs, EnumeratedNetwork.sign])
      · simp only [apply_ite Prod.snd, hs]; split_ifs
        · exact valid_buffer_transmit codec hst _ _ _ (by simp
            [EnumeratedNetwork.sign])
        · exact valid_buffer_empty codec
    · simp only [handleActive, hm, apply_ite Prod.snd, hs]
      split_ifs <;> (try split) <;> first
          | exact valid_buffer_empty codec
          | exact valid_buffer_transmit codec hst _ _ _ (by simp)
          | exact valid_buffer_transmitAll_nosigs codec ht hst _ _ _
              (by simp [EnumeratedNetwork.sign])

theorem handleHelper_valid (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (ctx : RelayedVoteAPI.Context) (evt : Event)
    (ht : TransmitAdds sys.transmit) (hst : TransmitSends sys.transmit)
    (hs : sys.sign = EnumeratedNetwork.sign) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (handleHelper codec node ⟨sys, ∅, ctx, evt⟩).2 := by
  simp only [handleHelper]
  split_ifs
  · exact valid_buffer_empty codec
  · exact handleActive_valid codec node sys ctx evt ht hst hs

theorem processNewVoteHelper_verify (chk : RelayedVoteAPI.CheckViewProofQ)
    (codec : Codec.Bytes Message) (node : Node LazySignature)
    (v v' : Verifier) (evt : Event)
    (hv : ∀ s d sig, (codec.dec d).isSome = true → v s d sig = v' s d sig) :
    processNewVoteHelper chk codec node v evt =
      processNewVoteHelper chk codec node v' evt := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rfl
  · rfl
  · rcases hm : codec.dec emsg with _ |
        (_ | ⟨src, data, proof⟩ | _ | ⟨vd, vs, proof⟩)
    · simp only [processNewVoteHelper, hm]
    · simp only [processNewVoteHelper, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _)
      · simp only [processNewVoteHelper, hm, hd]
      · simp only [processNewVoteHelper, hm, hd, hv src data esigs[0]!
            (by simp [hd])]
      all_goals simp only [processNewVoteHelper, hm, hd]
    all_goals simp only [processNewVoteHelper, hm]

theorem processNewVoteHelper2_verify (unseal_ : PreprepareAPI.UnsealQ)
    (codec : Codec.Bytes Message) (node : Node LazySignature)
    (v v' : Verifier) (evt : Event)
    (hv : ∀ s d sig, (codec.dec d).isSome = true → v s d sig = v' s d sig) :
    processNewVoteHelper2 unseal_ codec node v evt =
      processNewVoteHelper2 unseal_ codec node v' evt := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rfl
  · rfl
  · rcases hm : codec.dec emsg with _ |
        (_ | ⟨src, data, proof⟩ | _ | ⟨vd, vs, proof⟩)
    · simp only [processNewVoteHelper2, hm]
    · simp only [processNewVoteHelper2, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _)
      · simp only [processNewVoteHelper2, hm, hd]
      · simp only [processNewVoteHelper2, hm, hd, hv src data esigs[0]!
            (by simp [hd])]
      all_goals simp only [processNewVoteHelper2, hm, hd]
    · simp only [processNewVoteHelper2, hm]
    · simp only [processNewVoteHelper2, hm, certificateFromLeader,
        hv (leader node) emsg esigs[0]! (by simp [hm]),
        verifyCertificate_verify codec v v' _ _ hv]
      rfl

theorem processNewCertificate_verify (chk : RelayedVoteAPI.CheckViewProofQ)
    (codec : Codec.Bytes Message) (node : Node LazySignature)
    (v v' : Verifier) (emsg : Runtime.Message) (esigs : List Signature)
    (votedata : Runtime.Message)
    (voters : List (NodeID × Signature))
    (proof : Option ProtocolDefinitions.ViewProof)
    (hv : ∀ s d sig, (codec.dec d).isSome = true → v s d sig = v' s d sig)
    (hm : (codec.dec emsg).isSome = true) :
    processNewCertificate chk codec node v emsg esigs votedata voters proof =
      processNewCertificate chk codec node v' emsg esigs votedata voters
        proof := by
  simp only [processNewCertificate, certificateFromLeader,
    hv (leader node) emsg esigs[0]! hm,
    verifyCertificate_verify codec v v' _ _ hv]
  rfl

theorem verify_signedFilter {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope)
    (src : NodeID) (data : Runtime.Message) (sig : Signature)
    (h : (codec.dec data).isSome = true) :
    EnumeratedNetwork.verify crypto honest signed src data sig =
      EnumeratedNetwork.verify crypto honest
          (ProofBuilder.signedFilter codec signed)
        src data sig := by
  ext u
  have : EnumeratedNetwork.Envelope.mk src data ∈ ProofBuilder.signedFilter
      codec signed ↔
      EnumeratedNetwork.Envelope.mk src data ∈ signed := by
    simp only [ProofBuilder.signedFilter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨env, ⟨hm, _⟩, he⟩
      have : env = EnumeratedNetwork.Envelope.mk src data := by
        cases env; simpa using he
      subst this; exact hm
    · intro hm; exact ⟨_, ⟨hm, h⟩, rfl⟩
  simp only [EnumeratedNetwork.verify, this]

end ProgramHandleValidHelpers

open RelayedVoteImplementation in
theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message) :
    ProofBuilder.ProgramHandleValid RelayedVoteImplementation.program
      RelayedVoteImplementation.interface crypto codec Eq
      AbstractRelayedVote.QueryEquivalence := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed time
  simp only [ProofBuilder.ProgramHandleValidAt, ProgramCodec.program,
    RelayedVoteImplementation.program, RelayedVoteImplementation.handle,
    Runtime.Input.atNodes]
  obtain ⟨sys0, env, ctx0, evt⟩ := inputb
  have hv : ∀ s d sig, (codec.dec d).isSome = true →
      node.params.dir.verifier (EnumeratedNetwork.verifyKey crypto honest
          signed) s d sig =
        node.params.dir.verifier (EnumeratedNetwork.verifyKey crypto honest
          (ProofBuilder.signedFilter codec signed)) s d sig :=
    fun s d sig h => by
      ext u; cases u
      exact EnumeratedNetwork.atNodes_verify_congr _ _ _ _ _ _ _ _ (fun src =>
        congrArg (·.force ())
          (verify_signedFilter crypto codec honest signed src d sig h))
  have ht : TransmitAdds (node.params.dir.transmitter
      EnumeratedNetwork.transmit) :=
    EnumeratedNetwork.transmitter_union node.params.dir
  have hst : TransmitSends (node.params.dir.transmitter
      EnumeratedNetwork.transmit) :=
    EnumeratedNetwork.transmitter_mem node.params.dir
  refine ⟨?env, ?valid, ?verify, ?ctx, ?query⟩
  case env => exact handleHelper_env _ _ _ _ _ _ ht
  case valid => exact handleHelper_valid _ _ _ _ _ ht hst rfl
  case verify => exact handleHelper_verify _ _ _ _ _ _ _ hv
  case ctx => nofun
  case query =>
    refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩
    · intro cert
      simp only [EnumeratedNetwork.procedures, interface, interfaceHelper,
          ProgramQuery.Input.atNodes, ProgramQuery.Cryptography.atNodes,
          checkCertificate, checkCertificateHelper]
      split_ifs
      · rfl
      · rw [verifyCertificate_verify _ _ _ _ _ hv]
    · intro check check' hc
      have : check = check' := by funext pf; ext u; cases u; exact hc pf
      subst this
      simp only [EnumeratedNetwork.procedures, interface, interfaceHelper,
          ProgramQuery.Input.atNodes, ProgramQuery.Cryptography.atNodes,
          checkSendableMessage, checkSendableVote, processNewVote]
      simp only [processNewVoteHelper_verify _ _ _ _ _ _ hv]
      split
      · split
        · rfl
        · rename_i hdec
          exact processNewCertificate_verify _ _ _ _ _ _ _ _ _ _ hv
            (by simp [hdec])
        · rfl
      · rfl
    · intro un un' hu
      have : un = un' := by funext pf; ext u : 2; cases u; exact hu pf
      subst this
      simp only [EnumeratedNetwork.procedures, interface, interfaceHelper,
          ProgramQuery.Input.atNodes, ProgramQuery.Cryptography.atNodes,
          checkEnterView]
      split_ifs
      · exact processNewVoteHelper2_verify _ _ _ _ _ _ hv
      · rfl

structure Private where
  nodes : List (Option (RelayedVoteImplementation.Node LazySignature))
  signed : Finset EnumeratedNetwork.Envelope
  deriving DecidableEq, Inhabited

noncomputable def PrivateAcceptHelper {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  let honest := EnumeratedNetwork.honestNodes priv.nodes
  let input : NodeRuntime.QueryInput LazySignature :=
    { sys :=
        { sign := EnumeratedNetwork.sign,
            verify := EnumeratedNetwork.verify crypto
           honest priv.signed, hash := crypto.hash },
      evt := .message msg sigs }
  id < priv.nodes.length ∧
  priv.nodes[id]!.isSome = true ∧
  priv.nodes[id]!.get!.vproof.isSome = true ∧
  (RelayedVoteImplementation.processNewVote codec priv.nodes[id]!.get!
    input.sys.verify (.message msg sigs) pfcheck).isSome = true

noncomputable def PrivateAccept {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  PrivateAcceptHelper crypto codec pfcheck priv id msg sigs

theorem privateAccept_equivalence {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message) :
    AbstractRelayedVote.AcceptEquivalence (PrivateAccept crypto codec) := by
  intro check check' priv id msg sigs heq
  have hc : check = check' := by funext pf; ext u; cases u; exact heq pf
  subst hc; rfl

noncomputable def decodeVoteAnyway {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (raw : Runtime.Message) (sigs : List Signature) :
    Option AbstractRelayedVote.Vote :=
  let res := codec.dec raw
  match res with
  | some (.vote src data proof) =>
    if sigs.length = 1 then
      let sig := sigs[0]!
      match codec.dec data with
      | some (.rawVote val) =>
        if EnumeratedNetwork.ValidSig crypto src data sig then
          some { src := src, raw := data, val := val, proof := proof }
        else
          none
      | _ => none
    else
      none
  | _ => none

noncomputable def voteNewCertificateHelper {Nonce : Type}
    (crypto : Cryptosystem Nonce) (priv : Private) (id : NodeID)
    (src : NodeID) (data : Runtime.Message) (sigs : List Signature) :
    List (NodeID × Signature) :=
  if id < priv.nodes.length ∧ priv.nodes[id]!.isSome = true ∧
    sigs.length = 1 then
    let ndata := priv.nodes[id]!.get!
    let vlist := if h : data ∈ ndata.voters then ndata.voters.get data h else []
    let nvotes := vlist.length
    let verify :=
        EnumeratedNetwork.verify crypto
            (AbstractRelayedVote.seqHonest priv.nodes)
        priv.signed
    if src ∉ ndata.votes ∧ src < priv.nodes.length ∧
        verify src data sigs[0]! () = true ∧
        Quorum.supermajority priv.nodes.length (nvotes + 1) = true then
      vlist ++ [(src, sigs[0]!)]
    else
      []
  else
    []

noncomputable def voteNewCertificate {Nonce : Type}
    (crypto : Cryptosystem Nonce) (priv : Private) (id : NodeID)
    (src : NodeID) (data : Runtime.Message) (sigs : List Signature) :
    List (NodeID × Signature) :=
  voteNewCertificateHelper crypto priv id src data sigs

def interpretParams (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature))) :
    AbstractRelayedVote.Parameters :=
  let honest := AbstractRelayedVote.seqHonest nodes
  let id := SeqUtil.find honest

  if id < nodes.length ∧ nodes[id]!.isSome = true then
    let node := nodes[id]!.get!
    node.params.toPublicParameters
  else
    { leader0 := 0, view := 0 }

def interpretLeader (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature))) : NodeID :=
  AbstractRelayedVote.leaderOf (interpretParams nodes) nodes.length

def LeaderHonestNodes (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature))) : Prop :=
  interpretLeader nodes < nodes.length ∧
    nodes[interpretLeader nodes]!.isSome = true

def LeaderHoldsNodes (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature))) : Prop :=
  LeaderHonestNodes nodes ∧
    nodes[interpretLeader nodes]!.get!.cert.isSome = true ∧
  ∀ i, i < nodes.length → nodes[i]!.isSome = true →
    nodes[i]!.get!.vproof.isSome = true

noncomputable def privateCheckCertificate {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (priv : Private)
    (cert : ValueCertificate) : Option ViewValue :=
  let params := interpretParams priv.nodes
  if cert.view ≠ params.view then
    none
  else
    let scert : RelayedVoteImplementation.Certificate :=
      { votedata := cert.votedata, voters := cert.voters }
    let honest := AbstractRelayedVote.seqHonest priv.nodes
    let verify := EnumeratedNetwork.verify crypto honest priv.signed
    RelayedVoteImplementation.verifyCertificate codec verify
        priv.nodes.length scert ()

theorem privateCheckCertificate_decodes {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (priv : Private) :
    AbstractRelayedVote.CheckCertificateDecodes
      (privateCheckCertificate crypto codec) priv codec := by
  intro cert h
  cases hd : codec.dec cert.votedata with
  | some _ => rfl
  | none =>
    simp only [privateCheckCertificate,
        RelayedVoteImplementation.verifyCertificate, hd] at h
    split_ifs at h <;> simp [RuntimeLibrary.futureNone] at h

def decodeCertAnyway (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (raw : Runtime.Message) (sigs : List Signature) :
    Option (Runtime.Message × List (NodeID × Signature) × Option ViewProof) :=
  match codec.dec raw with
  | some (.certificate votedata voters proof) => some (votedata, voters, proof)
  | _ => none

def privateFromLeader {Nonce : Type} (crypto : Cryptosystem Nonce)
    (priv : Private) (ldr : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Prop :=
  sigs.length = 1 ∧
  EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes priv.nodes)
    priv.signed ldr msg sigs[0]! () = true

noncomputable def validator {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message) :
    AbstractRelayedVote.PrivateCall Private :=
  { Accept := PrivateAccept crypto codec,
    decode := decodeVoteAnyway crypto codec,
    decodeCert := decodeCertAnyway codec,
    newCertificate := voteNewCertificate crypto,
    certx := privateCheckCertificate crypto codec,
    fromLeader := privateFromLeader crypto }

theorem validator_initCheckDecodes {Nonce : Type} (crypto : Cryptosystem Nonce) :
    AbstractRelayedVote.InitCheckDecodes (validator crypto) :=
  fun codec priv cert h => privateCheckCertificate_decodes crypto codec priv cert h

abbrev Route (Nonce : Type) :=
  AbstractRelayedVote.Route Private RelayedVoteAPI.Parameters
    (RelayedVoteImplementation.Node LazySignature)
      RelayedVoteImplementation.Message
    Nonce Nat

def messageEventCreatedSet
    (evts : Finset EnumeratedNetwork.MessageEvent) : Finset Time :=
  evts.image (fun evt => evt.created)

noncomputable def pendingVotesBetween
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (dest : NodeID)
    (src : NodeID) : Finset EnumeratedNetwork.MessageEvent :=
  pendingm.filter (fun evt =>
    evt.src = src ∧ evt.dest = dest ∧ (codec.dec evt.msg).isSome = true ∧
      (match (codec.dec evt.msg).get! with | .vote .. => True | _ => False))

noncomputable def firstPendingVoteBetween
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature)))
    (dest : NodeID) (src : NodeID) : Option EnumeratedNetwork.MessageEvent :=
  let pending := pendingVotesBetween codec pendingm dest src
  if src < nodes.length ∧ nodes[src]!.isSome = true ∧
      nodes[src]!.get!.send.isSome = true ∧ pending.card > 0 then
    let created := Set_.min_ (messageEventCreatedSet pending)

    let data := codec.enc (.rawVote nodes[src]!.get!.send.get!)

    let vote0 := codec.enc (.vote src data none)
    let evt0 : EnumeratedNetwork.MessageEvent :=
      { created := created, dest := dest, src := src, msg := vote0,
          sigs := [data] }
    if evt0 ∈ pending then
      some evt0
    else if nodes[src]!.get!.vproof.isSome then
      let vproof := nodes[src]!.get!.vproof.get!.1
      let vote1 := codec.enc (.vote src data (some vproof))
      let evt1 : EnumeratedNetwork.MessageEvent :=
        { created := created, dest := dest, src := src, msg := vote1,
            sigs := [data] }
      if evt1 ∈ pending then
        some evt1
      else
        none
    else
      none
  else
    none

noncomputable def pendingRetriesBetween
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (dest : NodeID)
    (src : NodeID) : Finset EnumeratedNetwork.MessageEvent :=
  pendingm.filter (fun evt =>
    evt.src = src ∧ evt.dest = dest ∧ (codec.dec evt.msg).isSome = true ∧
      (match (codec.dec evt.msg).get! with | .retry .. => True | _ => False))

noncomputable def firstPendingRetryBetween
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature)))
    (dest : NodeID) (src : NodeID) : Option EnumeratedNetwork.MessageEvent :=
  let pending := pendingRetriesBetween codec pendingm dest src
  if pending.card > 0 then
    let created := Set_.min_ (messageEventCreatedSet pending)

    let retry := codec.enc (.retry src)
    let evt : EnumeratedNetwork.MessageEvent :=
      { created := created, dest := dest, src := src, msg := retry, sigs := [] }
    if evt ∈ pending then
      some evt
    else
      none
  else
    none

noncomputable def pendingCertificatesBetween
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (dest : NodeID)
    (src : NodeID) : Finset EnumeratedNetwork.MessageEvent :=
  pendingm.filter (fun evt =>
    evt.src = src ∧ evt.dest = dest ∧ (codec.dec evt.msg).isSome = true ∧
      (match (codec.dec evt.msg).get! with
        | .certificate .. => True
        | _ => False))

noncomputable def firstPendingCertificateBetween
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature)))
    (dest : NodeID) (src : NodeID) : Option EnumeratedNetwork.MessageEvent :=
  let pending := pendingCertificatesBetween codec pendingm dest src
  if src < nodes.length ∧ nodes[src]!.isSome = true ∧
      nodes[src]!.get!.cert.isSome = true ∧ pending.card > 0 then
    let created := Set_.min_ (messageEventCreatedSet pending)

    let c := nodes[src]!.get!.cert.get!.1

    let cert0 := codec.enc (.certificate c.votedata c.voters none)
    let evt0 : EnumeratedNetwork.MessageEvent :=
      { created := created, dest := dest, src := src, msg := cert0,
          sigs := if src = interpretLeader nodes then [cert0] else [] }
    if evt0 ∈ pending then
      some evt0
    else if nodes[src]!.get!.vproof.isSome then
      let vproof := nodes[src]!.get!.vproof.get!.1
      let cert1 := codec.enc (.certificate c.votedata c.voters (some vproof))
      let evt1 : EnumeratedNetwork.MessageEvent :=
        { created := created, dest := dest, src := src, msg := cert1,
            sigs := if src = interpretLeader nodes then [cert1] else [] }
      if evt1 ∈ pending then
        some evt1
      else
        none
    else
      none
  else
    none

noncomputable def honestDeadlineBetween
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (delay : Time)
        (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature)))
    (dest : NodeID) (src : NodeID) : Time :=
  if dest < nodes.length ∧ nodes[dest]!.isSome = true ∧
    (src ∈ nodes[dest]!.get!.votes ∨ nodes[dest]!.get!.cert.isSome = true) then
    0
  else
    let evt := firstPendingVoteBetween codec pendingm nodes dest src
    if evt.isSome then
      evt.get!.created + delay + 1
    else
      let evt2 := firstPendingCertificateBetween codec pendingm nodes dest src
      if evt2.isSome then
        evt2.get!.created + delay + 1
      else
        let evt1 := firstPendingRetryBetween codec pendingm nodes src dest
        if evt1.isSome then
          evt1.get!.created + delay + delay + 2
        else
          0

noncomputable def TransmissionPending
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (dest : NodeID) (src : NodeID) : Prop :=
  let evt := firstPendingVoteBetween codec st.sched.pendingm st.nodes dest src
  let evt1 := firstPendingRetryBetween codec st.sched.pendingm st.nodes src dest
  let evt2 :=
    firstPendingCertificateBetween codec st.sched.pendingm st.nodes dest src
  src < st.nodes.length ∧
  dest < st.nodes.length ∧
  st.nodes[src]!.isSome = true ∧
  st.nodes[dest]!.isSome = true ∧
  (evt.isSome = true ∨ evt1.isSome = true ∨ evt2.isSome = true)

noncomputable def voteDeadlineSet
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (delay : Time)
        (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature))) :
    Finset Time :=
  ((Finset.range nodes.length).filter (fun src =>
      nodes[src]!.isSome = true)).image (fun src =>
    honestDeadlineBetween codec delay pendingm nodes (interpretLeader nodes)
      src)

noncomputable def honestRelayDeadline
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (delay : Time)
        (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature)))
    (dest : NodeID) : Time :=
  let leader := interpretLeader nodes
  if dest < nodes.length ∧ nodes[dest]!.isSome = true ∧
      nodes[dest]!.get!.cert.isSome = true then
    0
  else
    let evt := firstPendingCertificateBetween codec pendingm nodes dest leader
    if evt.isSome then
      evt.get!.created + delay + 1
    else if ¬ (leader < nodes.length ∧ nodes[leader]!.isSome = true ∧
        nodes[leader]!.get!.cert.isSome = true) then
      Set_.max_ (voteDeadlineSet codec delay pendingm nodes) + delay + 1
    else
      let evt1 := firstPendingRetryBetween codec pendingm nodes leader dest
      if evt1.isSome then
        evt1.get!.created + delay + delay + 2
      else
        0

noncomputable def honestDeadlineSet
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (delay : Time)
        (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature))) :
    Finset Time :=
  ((Finset.range nodes.length).filter (fun dest =>
      nodes[dest]!.isSome = true)).image (fun dest =>
    honestRelayDeadline codec delay pendingm nodes dest)

noncomputable def TransmissionLive
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature)))
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (src : NodeID)
    (dest : NodeID) : Prop :=
  src < nodes.length ∧
  nodes[src]!.isSome = true ∧
  dest < nodes.length ∧
  nodes[dest]!.isSome = true ∧

  nodes[src]!.get!.send.isSome = true ∧
  nodes[src]!.get!.vproof.isSome = true
  →
  (pendingVotesBetween codec pendingm dest src).card > 0 ∨
  (pendingRetriesBetween codec pendingm src dest).card > 0 ∨
  (pendingCertificatesBetween codec pendingm dest src).card > 0 ∨
  src ∈ nodes[dest]!.get!.votes ∨
  nodes[dest]!.get!.cert.isSome = true

noncomputable def RelayLive
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature)))
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (leader : NodeID)
    (dest : NodeID) : Prop :=
  leader < nodes.length ∧
  nodes[leader]!.isSome = true ∧
  dest < nodes.length ∧
  nodes[dest]!.isSome = true ∧

  nodes[leader]!.get!.cert.isSome = true
  →
  (pendingCertificatesBetween codec pendingm dest leader).card > 0 ∨
  (pendingRetriesBetween codec pendingm leader dest).card > 0 ∨
  nodes[dest]!.get!.cert.isSome = true

noncomputable def AllHonestNodesTransmissionLive
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature)))
    (pendingm : Finset EnumeratedNetwork.MessageEvent) : Prop :=
  (∀ src, TransmissionLive codec nodes pendingm src (interpretLeader nodes)) ∧
  (∀ dest, RelayLive codec nodes pendingm (interpretLeader nodes) dest)

def IsRawEnv (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (env : EnumeratedNetwork.Envelope) : Prop :=
  ∃ v, env.msg = codec.enc (.rawVote v)

def SignedEnvelopeInvar (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (env : EnumeratedNetwork.Envelope) : Prop :=
  env ∈ st.sched.signed ∧
  env.src < st.nodes.length ∧
  st.nodes[env.src]!.isSome = true
  →
  (IsRawEnv codec env →
    st.nodes[env.src]!.get!.send.isSome = true ∧
    env.msg = codec.enc (.rawVote st.nodes[env.src]!.get!.send.get!)) ∧
  (¬ IsRawEnv codec env →
    RelayedVoteImplementation.isLeader st.nodes[env.src]!.get! = true ∧
    st.nodes[env.src]!.get!.cert.isSome = true ∧
    ∃ proof, env.msg = codec.enc (.certificate
      st.nodes[env.src]!.get!.cert.get!.1.votedata
      st.nodes[env.src]!.get!.cert.get!.1.voters proof))

def SignedEnvelopesInvar (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  ∀ env, SignedEnvelopeInvar codec st env

def PendingVoteInvar (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (evt : EnumeratedNetwork.MessageEvent) : Prop :=
  evt ∈ st.sched.pendingm ∧
  evt.src < st.nodes.length ∧ st.nodes[evt.src]!.isSome = true ∧
  evt.dest < st.nodes.length ∧ st.nodes[evt.dest]!.isSome = true ∧
  (codec.dec evt.msg).isSome = true
  →
  ((match (codec.dec evt.msg).get! with | .vote .. => True | _ => False) →
    st.nodes[evt.src]!.get!.send.isSome = true ∧
    (evt.msg = codec.enc (.vote evt.src
        (codec.enc (.rawVote st.nodes[evt.src]!.get!.send.get!)) none) ∨
      (st.nodes[evt.src]!.get!.vproof.isSome = true ∧
        evt.msg = codec.enc (.vote evt.src
          (codec.enc (.rawVote st.nodes[evt.src]!.get!.send.get!))
          (some st.nodes[evt.src]!.get!.vproof.get!.1)))) ∧
    evt.sigs = [codec.enc (.rawVote st.nodes[evt.src]!.get!.send.get!)])

def PendingVotesInvar (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  ∀ evt, PendingVoteInvar codec st evt

def PendingCertificateInvar
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (evt : EnumeratedNetwork.MessageEvent) : Prop :=
  evt ∈ st.sched.pendingm ∧
  evt.src < st.nodes.length ∧ st.nodes[evt.src]!.isSome = true ∧
  evt.dest < st.nodes.length ∧ st.nodes[evt.dest]!.isSome = true ∧
  (codec.dec evt.msg).isSome = true
  →
  ((match (codec.dec evt.msg).get! with
      | .certificate .. => True
      | _ => False) →
    st.nodes[evt.src]!.get!.cert.isSome = true ∧
    ((evt.src = interpretLeader st.nodes ∧ evt.msg = codec.enc (.certificate
          st.nodes[evt.src]!.get!.cert.get!.1.votedata
          st.nodes[evt.src]!.get!.cert.get!.1.voters none)) ∨
      (st.nodes[evt.src]!.get!.vproof.isSome = true ∧
        evt.msg = codec.enc (.certificate
          st.nodes[evt.src]!.get!.cert.get!.1.votedata
          st.nodes[evt.src]!.get!.cert.get!.1.voters
          (some st.nodes[evt.src]!.get!.vproof.get!.1)))) ∧
    evt.sigs = if evt.src = interpretLeader st.nodes then [evt.msg] else [])

def PendingCertificatesInvar
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  ∀ evt, PendingCertificateInvar codec st evt

def StableOk (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  AllHonestNodesTransmissionLive codec st.nodes st.sched.pendingm ∧
  SignedEnvelopesInvar codec st ∧
  PendingVotesInvar codec st ∧
  PendingCertificatesInvar codec st

def SendProofInvarAt
    (node : RelayedVoteImplementation.Node LazySignature) : Prop :=
  node.send.isSome = true → node.vproof.isSome = true

def SendProofInvar (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature))) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
    SendProofInvarAt nodes[id]!.get!

def SignedVoteInvar (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (env1 env2 : EnumeratedNetwork.Envelope) : Prop :=
  env1 ∈ st.sched.signed ∧
  env2 ∈ st.sched.signed ∧
  env1.src = env2.src ∧
  env1.src < st.nodes.length ∧
  st.nodes[env1.src]!.isSome = true
  →
  IsRawEnv codec env1 → IsRawEnv codec env2 →
  env1.msg = env2.msg

def SignedVotesInvar (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  ∀ env1 env2, SignedVoteInvar codec st env1 env2

def signedBy (st : RelayedNetwork.State) (id : NodeID) :
    Finset EnumeratedNetwork.Envelope :=
  st.sched.signed.filter (fun env => env.src = id)

noncomputable def chooseVote
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (signed : Finset EnumeratedNetwork.Envelope)
        (id : NodeID) : Option ViewValue :=
  if h : ∃ v : ViewValue,
      ({ src := id, msg := codec.enc
          (.rawVote v) } : EnumeratedNetwork.Envelope) ∈
        signed then
    some (Classical.choose h)
  else
    none

def RetiredOf (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID)
    (node : RelayedVoteImplementation.Node LazySignature) : Prop :=
  node.send.isNone = true ∧ (chooseVote codec (signedBy st id) id).isSome = true

def RetiredResetAt (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID)
    (node : RelayedVoteImplementation.Node LazySignature) : Prop :=
  RetiredOf codec st id node → node.vproof.isNone = true ∧
    node.cert.isNone = true

def RetiredReset (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    RetiredResetAt codec st id st.nodes[id]!.get!

def CtxOk (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  SendProofInvar st.nodes ∧
  SignedVotesInvar codec st ∧
  RetiredReset codec st

noncomputable def sendOf (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID)
    (node : RelayedVoteImplementation.Node LazySignature) : Option ViewValue :=
  if node.send.isSome then
    node.send
  else
    chooseVote codec (signedBy st id) id

noncomputable def interpretNodeHelper
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID)
    (node : RelayedVoteImplementation.Node LazySignature) :
    AbstractRelayedVote.Node :=
  let cert :=
    if node.cert.isSome then
      some (({ view := (interpretParams st.nodes).view,
                votedata := node.cert.get!.1.votedata,
                voters := node.cert.get!.1.voters } : ValueCertificate),
        node.cert.get!.2)
    else
      none
  { vproof := node.vproof, send := sendOf codec st id node, recv := cert,
    retired := decide (RetiredOf codec st id node) }

noncomputable def interpretNode
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (params : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (id : NodeID)
    (node : RelayedVoteImplementation.Node LazySignature) :
    AbstractRelayedVote.Node :=
  interpretNodeHelper codec st id node

noncomputable def interpretDeadline
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (params : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) : Option Time :=
  let pstable := StableOk codec st
  let nodes := ProofBuilder.interpretNodes interpretNode codec params st
  let send0 := AbstractRelayedVote.computeSend nodes
  if ¬ CtxOk codec st then
    none
  else if AbstractRelayedVote.AllDelivered nodes then
    none
  else if pstable ∧ LeaderHonestNodes st.nodes ∧ send0.isSome = true ∧
        (AbstractRelayedVote.UnanimousSend nodes send0 ∨
          LeaderHoldsNodes st.nodes) then
    some (Set_.max_
        (honestDeadlineSet codec st.sched.delay st.sched.pendingm st.nodes))
  else
    none

def interpretPrivate (st : RelayedNetwork.State) : Private :=
  { nodes := st.nodes, signed := st.sched.signed }

noncomputable def interpretExtra
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (params : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) : AbstractRelayedVote.ExtraState Private :=
  { params := interpretParams st.nodes,
    priv := interpretPrivate st,
    ctxok := decide (CtxOk codec st),
    pstable := decide (StableOk codec st),
    deadline := interpretDeadline codec params st,
    broken := decide (¬ SignedVotesInvar codec st) }

def proofOf (vproof : Option (ViewProof × ViewValue ×
    Option ValueCertificate)) : Option ViewProof :=
  if vproof.isSome then some vproof.get!.1 else none

def SignedVote (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID) (v : ViewValue) : Prop :=
  ({ src := id, msg := codec.enc (.rawVote v) } : EnumeratedNetwork.Envelope) ∈
    st.sched.signed

noncomputable def nextPrivate {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (tr : RelayedNetwork.Transition Nonce) :
    Private :=
  let st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st tr
  interpretPrivate st'

noncomputable def nextDeadline {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (params : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (tr : RelayedNetwork.Transition Nonce) :
    Option Time :=
  let st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st tr
  interpretDeadline codec params st'

noncomputable def nextSend {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (tr : RelayedNetwork.Transition Nonce) :
    Option ViewValue :=
  let st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st tr
  match tr with
  | .local_ dest _ _ =>
    if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true then
      sendOf codec st' dest st'.nodes[dest]!.get!
    else
      none
  | .global _ => none

def nodeAt {Nonce : Type} (ast : AbstractRelayedVote.State Private)
    (atr : AbstractRelayedVote.Transition Private Nonce) :
      AbstractRelayedVote.Node :=
  match atr.base with
  | .local_ dest _ _ =>
    if dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true then
      ast.nodes[dest]!.get!
    else
      { vproof := none, send := none, recv := none, retired := false }
  | .global _ =>
    { vproof := none, send := none, recv := none, retired := false }

noncomputable def nextRecv {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (tr : RelayedNetwork.Transition Nonce) :
    Option (ValueCertificate × ViewValue) :=
  let st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st tr
  match tr with
  | .local_ dest _ _ =>
    if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true then
      (interpretNodeHelper codec st' dest st'.nodes[dest]!.get!).recv
    else
      none
  | .global _ => none

noncomputable def NextSendProofInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (tr : RelayedNetwork.Transition Nonce) : Prop :=
  let st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st tr
  CtxOk codec st'

noncomputable def ProtocolStable {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (tr : RelayedNetwork.Transition Nonce) : Prop :=
  let st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st tr
  StableOk codec st'

noncomputable def NextRetired {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (tr : RelayedNetwork.Transition Nonce) : Prop :=
  let st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st tr
  match tr with
  | .local_ dest _ _ =>
    dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      RetiredOf codec st' dest st'.nodes[dest]!.get!
  | .global _ => False

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (tr : RelayedNetwork.Transition Nonce) :
    AbstractRelayedVote.ExtraTransition Private :=
  { priv := nextPrivate crypto addr codec st tr,
    deadline := nextDeadline crypto addr codec cparams st tr,
    ctxok := decide (NextSendProofInvar crypto addr codec st tr),
    recv := nextRecv crypto addr codec st tr,
    pstable := decide (ProtocolStable crypto addr codec st tr),
    send := nextSend crypto addr codec st tr,
    retired := decide (NextRetired crypto addr codec st tr),
    broken := decide (¬ SignedVotesInvar codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr)) }

def PendingMessageInvar (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (evt : EnumeratedNetwork.MessageEvent) : Prop :=
  evt ∈ st.sched.pendingm → st.sched.stable = true ∧
    evt.created ≤ st.sched.time ∧
    (evt.dest < st.nodes.length → st.sched.time ≤ evt.created +
        st.sched.delay + 1) ∧
    (evt.src < st.nodes.length ∧ st.nodes[evt.src]!.isSome = true →
      (codec.dec evt.msg).isSome = true ∧
      ¬ (match
          (codec.dec evt.msg).get! with | .rawVote .. => True | _ => False) ∧
      ((match (codec.dec evt.msg).get! with | .retry .. => True | _ => False) →
        evt.msg = codec.enc (.retry evt.src) ∧
        evt.sigs = []))

def PendingMessagesInvar (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  ∀ evt, PendingMessageInvar codec st evt

theorem min_created_mem (pending : Finset EnumeratedNetwork.MessageEvent)
    (h : pending.card ≠ 0) :
    ∃ evt ∈ pending, evt.created =
      Set_.min_ (messageEventCreatedSet pending) := by
  have hne : (messageEventCreatedSet pending).card ≠ 0 := by
    simp only [messageEventCreatedSet, ne_eq, Finset.card_eq_zero,
        Finset.image_eq_empty]
    simpa using h
  have hs := Set_.min_spec (messageEventCreatedSet pending)
  rw [ite_eq_right hne] at hs
  obtain ⟨hm, _⟩ := hs
  simp only [messageEventCreatedSet, Finset.mem_image] at hm
  exact hm

theorem no_firstPendingVoteBetween
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (dest : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec) (h2 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar codec st)
    (h3 : (firstPendingVoteBetween codec st.sched.pendingm st.nodes dest
        src).isNone = true)
    (h4 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
      st.nodes[src]!.get!.send.isSome = true)
    (h5 : st.nodes[src]!.get!.vproof.isSome = true)
    (h6 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    (pendingVotesBetween codec st.sched.pendingm dest src).card = 0 := by
  by_contra hc
  obtain ⟨evt, hevt, hcr⟩ := min_created_mem _ hc
  have hevt' := hevt
  simp only [pendingVotesBetween, Finset.mem_filter] at hevt'
  obtain ⟨hp, hsrc, hdst, hdec, hvote⟩ := hevt'
  have hiv := hpv evt
  subst hsrc hdst
  obtain ⟨_, hmsg, hsigs⟩ := hiv ⟨hp, h4.1, h4.2.1, h6.1, h6.2, hdec⟩ hvote
  simp only [firstPendingVoteBetween] at h3
  rw [ite_eq_left ⟨h4.1, h4.2.1, h4.2.2, Nat.pos_of_ne_zero hc⟩] at h3
  have heta :
      (EnumeratedNetwork.MessageEvent.mk evt.created evt.dest evt.src
          evt.msg evt.sigs) =
      evt := rfl
  rw [← hcr, ← hsigs] at h3
  rcases hmsg with hmsg | ⟨_, hmsg⟩
  · rw [← hmsg, heta] at h3
    simp [hevt] at h3
  · rw [← hmsg, heta] at h3
    simp only [hevt, h5, ite_true] at h3
    split_ifs at h3 <;> simp at h3

theorem no_firstPendingRetryBetween
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (dest : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec) (h2 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar codec st)
    (h3 : (firstPendingRetryBetween codec st.sched.pendingm st.nodes dest
        src).isNone = true)
    (h4 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true) :
    (pendingRetriesBetween codec st.sched.pendingm dest src).card = 0 := by
  by_contra hc
  obtain ⟨evt, hevt, hcr⟩ := min_created_mem _ hc
  have hevt' := hevt
  simp only [pendingRetriesBetween, Finset.mem_filter] at hevt'
  obtain ⟨hp, hsrc, hdst, hdec, hretry⟩ := hevt'
  have hi := h2 evt hp
  subst hsrc hdst
  obtain ⟨_, _, _, hi⟩ := hi
  obtain ⟨_, _, hir⟩ := hi h4
  obtain ⟨hmsg, hsigs⟩ := hir hretry
  simp only [firstPendingRetryBetween] at h3
  rw [ite_eq_left (Nat.pos_of_ne_zero hc)] at h3
  have heta :
      (EnumeratedNetwork.MessageEvent.mk evt.created evt.dest evt.src
          evt.msg evt.sigs) =
      evt := rfl
  rw [← hcr, ← hsigs, ← hmsg, heta] at h3
  simp [hevt] at h3

theorem no_firstPendingCertificateBetween
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (dest : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec) (h2 : PendingMessagesInvar codec st)
    (hpc : PendingCertificatesInvar codec st)
    (h3 : (firstPendingCertificateBetween codec st.sched.pendingm st.nodes dest
        src).isNone = true)
    (h4 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
      st.nodes[src]!.get!.cert.isSome = true)
    (h5 : st.nodes[src]!.get!.vproof.isSome = true)
    (h6 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    (pendingCertificatesBetween codec st.sched.pendingm dest src).card = 0 := by
  by_contra hc
  obtain ⟨evt, hevt, hcr⟩ := min_created_mem _ hc
  have hevt' := hevt
  simp only [pendingCertificatesBetween, Finset.mem_filter] at hevt'
  obtain ⟨hp, hsrc, hdst, hdec, hcert⟩ := hevt'
  have hiv := hpc evt
  subst hsrc hdst
  obtain ⟨_, hmsg, hsigs⟩ := hiv ⟨hp, h4.1, h4.2.1, h6.1, h6.2, hdec⟩ hcert
  simp only [firstPendingCertificateBetween] at h3
  rw [ite_eq_left ⟨h4.1, h4.2.1, h4.2.2, Nat.pos_of_ne_zero hc⟩] at h3
  have heta :
      (EnumeratedNetwork.MessageEvent.mk evt.created evt.dest evt.src
          evt.msg evt.sigs) =
      evt := rfl
  rw [← hcr] at h3
  rcases hmsg with ⟨_, hmsg⟩ | ⟨_, hmsg⟩
  · rw [← hmsg, ← hsigs, heta] at h3
    simp [hevt] at h3
  · rw [← hmsg, ← hsigs, heta] at h3
    simp only [hevt, h5, ite_true] at h3
    split_ifs at h3 <;> simp at h3

def voterPartition (size : Nat)
    (voters : List (NodeID × Signature)) : Partition.T :=
  Dafny.Seq.gen size (fun i : Fin size =>
    decide (i.val ∈ RelayedVoteImplementation.voterIDs voters))

theorem voterPartition_spec (size : Nat) (voters : List (NodeID × Signature)) :
    size = (voterPartition size voters).length := by
  simp [voterPartition]

noncomputable def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (params : List (Option RelayedVoteAPI.Parameters))
    (atask : AbstractRelayedVote.Task) (st : RelayedNetwork.State) :
    Nat × RelayedNetwork.Task :=
  let ast := ProofBuilder.interpretStateExtra codec params interpretExtra
    interpretNode st
  let send := AbstractRelayedVote.computeSend ast.nodes
  let hpart := AbstractRelayedVote.seqHonest st.nodes
  let hsize := Partition.count hpart
  let leader := interpretLeader st.nodes
  if StableOk codec st ∧ send.isSome = true ∧ atask.dest < st.nodes.length ∧
      st.nodes[atask.dest]!.isSome = true ∧ LeaderHonestNodes st.nodes then
    let lnode := st.nodes[leader]!.get!
    if lnode.cert.isNone then
      let data := codec.enc (.rawVote send.get!)
      let voters :=
        if h : data ∈ lnode.voters then lnode.voters.get data h else []
      let vpart := voterPartition st.nodes.length voters
      let hvpart := Partition.and_ hpart vpart
      let hvsize := Partition.count hvpart

      let left := if hvsize ≤ hsize then hsize - hvsize else 0
      let nhvpart := Partition.compl_ hvpart hpart
      let src := SeqUtil.find nhvpart
      let evt :=
          firstPendingVoteBetween codec st.sched.pendingm st.nodes leader src

      if evt.isSome then
        (3 + left + left, .messageF evt.get!)
      else
        let evt2 := firstPendingCertificateBetween codec st.sched.pendingm
            st.nodes leader src
        if evt2.isSome then
          (3 + left + left, .messageF evt2.get!)
        else
          let evt1 := firstPendingRetryBetween codec st.sched.pendingm
              st.nodes src leader
          if evt1.isSome then
            (3 + left + left + 1, .messageF evt1.get!)
          else
            (0, .tickF)
    else if st.nodes[atask.dest]!.get!.cert.isNone then
      let evt := firstPendingCertificateBetween codec st.sched.pendingm
          st.nodes atask.dest leader
      if evt.isSome then
        (1, .messageF evt.get!)
      else
        let evt1 := firstPendingRetryBetween codec st.sched.pendingm
            st.nodes leader atask.dest
        if evt1.isSome then
          (2, .messageF evt1.get!)
        else
          (0, .tickF)
    else
      (0, .tickF)
  else
    (0, .tickF)

def NodeNoSupermajorityFor (node : RelayedVoteImplementation.Node LazySignature)
    (data : Runtime.Message) : Prop :=
  data ∈ node.voters →
    ¬ Quorum.supermajority node.params.size (node.voters.get! data).length =
      true

def NodeNoSupermajority
    (node : RelayedVoteImplementation.Node LazySignature) : Prop :=
  ∀ data, NodeNoSupermajorityFor node data

def NodeVotersInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : RelayedNetwork.State) (data : Runtime.Message)
    (voters : List (NodeID × Signature)) : Prop :=
  ∀ i : Nat, i < voters.length →
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let verify := EnumeratedNetwork.verify crypto honest st.sched.signed
    let src := voters[i]!.1
    let sig := voters[i]!.2
    verify src data sig () = true ∧
    src < st.nodes.length

def NodeVotersCollectionInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) (st : RelayedNetwork.State)
    (votes : Dafny.Map NodeID (Runtime.Message × Signature))
    (voters : Dafny.Map Runtime.Message (List (NodeID × Signature))) : Prop :=
  ∀ data, data ∈ voters →
    RelayedVoteImplementation.voterIDs (voters.get! data) ⊆ votes.keys ∧
    Partition.count (voterPartition st.nodes.length (voters.get! data)) =
      (voters.get! data).length ∧
    NodeVotersInvar crypto st data (voters.get! data)

def NodeVotesInvar (votes : Dafny.Map NodeID (Runtime.Message × Signature))
    (voters : Dafny.Map Runtime.Message (List (NodeID × Signature))) : Prop :=
  ∀ src, src ∈ votes → (votes.get! src).1 ∈ voters ∧
    src ∈ RelayedVoteImplementation.voterIDs (voters.get! (votes.get! src).1)

def NodeCertInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (node : RelayedVoteImplementation.Node LazySignature) : Prop :=
  node.cert.isSome = true →
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let verify := EnumeratedNetwork.verify crypto honest st.sched.signed
    RelayedVoteImplementation.verifyCertificate codec verify st.nodes.length
      node.cert.get!.1 () = some node.cert.get!.2

def LeaderNamed (params : List (Option RelayedVoteAPI.Parameters)) : Prop :=
  ∀ (i : Nat) (p : RelayedVoteAPI.Parameters), HonestNode params i p →
    p.leader0 < p.size

def NodeVotesDecodeRaw (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (node : RelayedVoteImplementation.Node LazySignature) : Prop :=
  ∀ src, src ∈ node.votes →
    ∃ v, codec.dec (node.votes.get! src).1 = some (.rawVote v)

def NodeInvar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID)
    (node : RelayedVoteImplementation.Node LazySignature) : Prop :=
  let params := interpretParams st.nodes

  node.params.toPublicParameters = params ∧
  node.params.size = st.nodes.length ∧
  node.params.id = id ∧
  (node.vproof.isNone = true → node.votes.size = 0) ∧
  (node.cert.isNone = true → NodeNoSupermajority node) ∧

  (node.send.isSome = true →
    ({ src := id, msg := codec.enc (.rawVote node.send.get!) } :
      EnumeratedNetwork.Envelope) ∈ st.sched.signed) ∧

  NodeVotesInvar node.votes node.voters ∧
  NodeVotersCollectionInvar crypto st node.votes node.voters ∧
  (node.cert.isSome = true → node.vproof.isSome = true) ∧
  NodeCertInvar crypto codec st node ∧
  node.params.dir.dir = (crypto.directory addr) ∧
  node.params.leader0 < node.params.size ∧
  NodeVotesDecodeRaw codec node

def NodesInvar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    NodeInvar crypto addr codec st id st.nodes[id]!.get!

def SignedRawInvar (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (env : EnumeratedNetwork.Envelope) : Prop :=
  env ∈ st.sched.signed ∧
  env.src < st.nodes.length ∧
  st.nodes[env.src]!.isSome = true
  →
  (codec.dec env.msg).isSome = true ∧
  (match (codec.dec env.msg).get! with
    | .rawVote .. => True
    | .certificate .. =>
      RelayedVoteImplementation.isLeader st.nodes[env.src]!.get! = true
    | _ => False) ∧
  env.msg = codec.enc (codec.dec env.msg).get!

def SignedRawsInvar (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  ∀ env, SignedRawInvar codec st env

def CRetiring {Nonce : Type} (st : RelayedNetwork.State)
    (tr : RelayedNetwork.Transition Nonce) : Prop :=
  match tr with
  | .local_ _ ctx l =>
    ctx.retire () = true ∧
        (match l with | .timeout time => time ≤ st.sched.time | _ => True)
  | .global _ => False

def SchedSigsSigned (s : EnumeratedNetwork.Schedule) : Prop :=
  ∀ evt ∈ s.pendingm, ∀ m ∈ evt.sigs,
    ({ src := evt.src, msg := m } : EnumeratedNetwork.Envelope) ∈ s.signed

def LeaderCertRelayed (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  interpretLeader st.nodes < st.nodes.length →
  st.nodes[interpretLeader st.nodes]!.isSome = true →
  st.nodes[interpretLeader st.nodes]!.get!.cert.isSome = true →
  ∃ env ∈ st.sched.signed, env.src = interpretLeader st.nodes ∧
    ¬ IsRawEnv codec env

def NonLeaderCertSigned (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  interpretLeader st.nodes < st.nodes.length →
  st.nodes[interpretLeader st.nodes]!.isSome = true →
  ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
    i ≠ interpretLeader st.nodes → st.nodes[i]!.get!.cert.isSome = true →
    ∃ proof, EnumeratedNetwork.Envelope.mk (interpretLeader st.nodes)
      (codec.enc (.certificate st.nodes[i]!.get!.cert.get!.1.votedata
        st.nodes[i]!.get!.cert.get!.1.voters proof)) ∈ st.sched.signed

def InvarHelper {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (params : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) : Prop :=
  NodesInvar crypto addr codec st ∧
  SignedRawsInvar codec st ∧
  PendingMessagesInvar codec st ∧
  Quorum.supermajority st.nodes.length
    (Partition.count (AbstractRelayedVote.seqHonest st.nodes)) = true ∧
  SchedSigsSigned st.sched ∧
  LeaderCertRelayed codec st ∧
  NonLeaderCertSigned codec st

def Invar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (params : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) : Prop :=
  InvarHelper crypto addr codec params st

def ContextValid (ctx : RelayedVoteAPI.Context) : Prop :=
  match ctx.interrupt () with
  | .wake proof _ _ => (ctx.unseal_ proof ()).isSome = true
  | _ => True

def ContextConsistent (st : RelayedNetwork.State)
    (ctx : RelayedVoteAPI.Context) : Prop :=
  ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
    st.nodes[id]!.get!.vproof.isSome = true →
    (ctx.unseal_ st.nodes[id]!.get!.vproof.get!.1 ()).isSome = true

noncomputable def refinement {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) : Route Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := fun _ => interpretTransition crypto addr,
    measure := measure_,
    Invar := Invar crypto addr }

def nodesSends (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature))) :
    List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome then nodes[i].get!.send else none)

theorem nodesSends_spec (nodes : List
        (Option (RelayedVoteImplementation.Node LazySignature))) :
    nodes.length = (nodesSends nodes).length := by
  simp [nodesSends]

end RelayedRemoveNetwork
