import Mathlib.Data.Finset.Prod
import Lib4.EphemeralVote.EphemeralNetwork
import Lib4.EphemeralVote.Spec
import Lib4.EphemeralVote.Guards
import Framework.Link.AbstractProof

open Runtime (NodeID Time Event Signature)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace EphemeralRemoveNetwork

noncomputable def systemInput {Nonce : Type}
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (inputb : Runtime.Input Buffer EphemeralVoteAPI.Context LazySignature) :
    Runtime.Input Buffer EphemeralVoteAPI.Context LazySignature :=
  let sys := EnumeratedNetwork.procedures crypto honest signed time
  { inputb with sys := sys }

section ProgramHandleValidHelpers
open EphemeralVoteImplementation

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

theorem transmitAdds_nodeTransmit (d : Runtime.Directory.Indexed) :
    TransmitAdds (EnumeratedNetwork.nodeTransmit d) := by
  intro buf i msg sigs
  simp only [EnumeratedNetwork.nodeTransmit]
  split <;> simp [EnumeratedNetwork.transmit]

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

theorem handleActive_env (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (env : Buffer) (ctx : EphemeralVoteAPI.Context) (evt : Event)
    (ht : TransmitAdds sys.transmit) :
    handleActive codec node ⟨sys, env, ctx, evt⟩ =
      ((handleActive codec node ⟨sys, ∅, ctx, evt⟩).1,
        env ∪ (handleActive codec node ⟨sys, ∅, ctx, evt⟩).2) := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with ⟨proof, val, ocert⟩ | ⟨val, proof⟩ | _
    · simp only [handleActive, hc]; split_ifs <;> simp only [Finset.union_empty]
    · simp only [handleActive, hc]
      split_ifs <;> simp only [transmitAll_union_of ht env, Finset.union_empty]
    · simp only [handleActive, hc, Finset.union_empty]
  · simp only [handleActive, Finset.union_empty]
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src | _)
    · simp only [handleActive, hm, Finset.union_empty]
    · simp only [handleActive, hm, Finset.union_empty]
    ·
      rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd] <;> refine Prod.ext ?_ ?_ <;>
        simp only [apply_ite Prod.fst, apply_ite Prod.snd, ite_self] <;>
        split_ifs <;> simp only [ht env, Finset.union_empty]
    · simp only [handleActive, hm]; split_ifs
      · simp only [ht env]
      · simp only [Finset.union_empty]
    · simp only [handleActive, hm, Finset.union_empty]

theorem handleHelper_env (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (env : Buffer) (ctx : EphemeralVoteAPI.Context) (evt : Event)
    (ht : TransmitAdds sys.transmit) :
    handleHelper codec node ⟨sys, env, ctx, evt⟩ =
      ((handleHelper codec node ⟨sys, ∅, ctx, evt⟩).1,
        env ∪ (handleHelper codec node ⟨sys, ∅, ctx, evt⟩).2) := by
  simp only [handleHelper]
  split_ifs
  · simp
  · exact handleActive_env codec node sys env ctx evt ht

theorem handleActive_verify (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (env : Buffer) (ctx : EphemeralVoteAPI.Context) (evt : Event) (v : Verifier)
    (hv : ∀ s d sig, (codec.dec d).isSome = true →
        sys.verify s d sig = v s d sig) :
    handleActive codec node ⟨sys, env, ctx, evt⟩ =
      handleActive codec node ⟨{ sys with verify := v }, env, ctx, evt⟩ := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rfl
  · rfl
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | _ | _)
    · simp only [handleActive, hm]
    · simp only [handleActive, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _)
      · simp only [handleActive, earlyKeep, hm, hd, Bool.false_and]
      · simp only [handleActive, earlyKeep, hm, hd, Bool.false_and]
      · simp only [handleActive, earlyKeep, hm, hd, Bool.false_and]
      · simp only [handleActive, earlyKeep, hm, hd, Bool.false_and]
      · simp only [handleActive, earlyKeep, hm, hd,
          hv src data esigs[0]! (by simp [hd])]
    · simp only [handleActive, hm]
    · simp only [handleActive, hm]

theorem handleHelper_verify (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (env : Buffer) (ctx : EphemeralVoteAPI.Context) (evt : Event) (v : Verifier)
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

private theorem valid_buffer_transmitAll {M : Type} (codec : Codec.Bytes M)
    {t : NodeRuntime.Transmitter Buffer LazySignature}
    (ht : TransmitAdds t) (hst : TransmitSends t)
    (m m' : M) (n : Nat) : ProofBuilder.TransmissionEncodingValidBuffer codec
      (RuntimeLibrary.transmitAll t ∅ (codec.enc m)
          [EnumeratedNetwork.sign (codec.enc m')] n) := by
  intro tx htx
  rcases mem_transmitAll_of ht hst _ _ _ _ _ htx with h | ⟨hm, hsg⟩
  · simp at h
  · rw [hm, hsg]
    exact ⟨⟨_, rfl⟩, fun i hi => by
      simp only [List.length_singleton, Nat.lt_one_iff]
          at hi; subst hi; exact ⟨_, rfl⟩⟩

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
    (ctx : EphemeralVoteAPI.Context) (evt : Event)
    (ht : TransmitAdds sys.transmit) (hst : TransmitSends sys.transmit)
    (hs : sys.sign = EnumeratedNetwork.sign) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (handleActive codec node ⟨sys, ∅, ctx, evt⟩).2 := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [handleActive, hc, apply_ite Prod.snd, ite_self, hs]
    · exact valid_buffer_empty codec
    · split_ifs
      · exact valid_buffer_empty codec
      · exact valid_buffer_transmitAll codec ht hst _ _ _
    · exact valid_buffer_empty codec
  · exact valid_buffer_empty codec
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src | _)
    · simp only [handleActive, hm]; exact valid_buffer_empty codec
    · simp only [handleActive, hm]; exact valid_buffer_empty codec
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, apply_ite Prod.snd, ite_self] <;>
                                           split_ifs <;>
        first
          | exact valid_buffer_empty codec
          | exact valid_buffer_transmit codec hst _ _ _ (by simp)
    · simp only [handleActive, hm, apply_ite Prod.snd, hs]; split_ifs
      · exact valid_buffer_transmit codec hst _ _ _ (by simp [EnumeratedNetwork.sign, voteData, voteDataOf])
      · exact valid_buffer_empty codec
    · simp only [handleActive, hm]; exact valid_buffer_empty codec

theorem handleHelper_valid (codec : Codec.Bytes Message)
    (node : Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (ctx : EphemeralVoteAPI.Context) (evt : Event)
    (ht : TransmitAdds sys.transmit) (hst : TransmitSends sys.transmit)
    (hs : sys.sign = EnumeratedNetwork.sign) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (handleHelper codec node ⟨sys, ∅, ctx, evt⟩).2 := by
  simp only [handleHelper]
  split_ifs
  · exact valid_buffer_empty codec
  · exact handleActive_valid codec node sys ctx evt ht hst hs

theorem processNewVoteHelper_verify (chk : EphemeralVoteAPI.CheckViewProofQ)
    (codec : Codec.Bytes Message) (node : Node LazySignature)
    (v v' : Verifier) (hash : Runtime.Hasher) (evt : Event)
    (hv : ∀ s d sig, (codec.dec d).isSome = true → v s d sig = v' s d sig) :
    processNewVoteHelper chk codec node v hash evt =
      processNewVoteHelper chk codec node v' hash evt := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rfl
  · rfl
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | _ | _)
    · simp only [processNewVoteHelper, hm]
    · simp only [processNewVoteHelper, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _)
      · simp only [processNewVoteHelper, hm, hd]
      · simp only [processNewVoteHelper, hm, hd]
      · simp only [processNewVoteHelper, hm, hd]
      · simp only [processNewVoteHelper, hm, hd]
      · simp only [processNewVoteHelper, hm, hd, hv src data esigs[0]!
            (by simp [hd])]
    · simp only [processNewVoteHelper, hm]
    · simp only [processNewVoteHelper, hm]

theorem processNewVoteHelper2_verify (unseal_ : PreprepareAPI.UnsealQ)
    (codec : Codec.Bytes Message) (node : Node LazySignature)
    (v v' : Verifier) (evt : Event)
    (hv : ∀ s d sig, (codec.dec d).isSome = true → v s d sig = v' s d sig) :
    processNewVoteHelper2 unseal_ codec node v evt =
      processNewVoteHelper2 unseal_ codec node v' evt := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rfl
  · rfl
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | _ | _)
    · simp only [processNewVoteHelper2, hm]
    · simp only [processNewVoteHelper2, hm]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _)
      · simp only [processNewVoteHelper2, hm, hd]
      · simp only [processNewVoteHelper2, hm, hd]
      · simp only [processNewVoteHelper2, hm, hd]
      · simp only [processNewVoteHelper2, hm, hd]
      · simp only [processNewVoteHelper2, hm, hd, hv src data esigs[0]!
            (by simp [hd])]
    · simp only [processNewVoteHelper2, hm]
    · simp only [processNewVoteHelper2, hm]

theorem verifyCertificate_verify (codec : Codec.Bytes Message)
    (hc : Codec.Invertible codec)
    (v v' : Verifier) (hash : Runtime.Hasher) (size : NodeID)
    (cert : Certificate)
    (hv : ∀ s d sig, (codec.dec d).isSome = true → v s d sig = v' s d sig) :
    verifyCertificate codec v hash size cert =
      verifyCertificate codec v' hash size cert := by
  have : asyncVerifyCertificateSigs codec v hash cert =
      asyncVerifyCertificateSigs codec v' hash cert := by
    simp only [asyncVerifyCertificateSigs]
    congr 1; funext i
    have hdec : codec.dec (codec.enc (.rawDigest (digestKey hash codec cert.votedata))) =
        some (.rawDigest (digestKey hash codec cert.votedata)) := by
      simpa [Codec.invertibleFor] using hc (.rawDigest (digestKey hash codec cert.votedata))
    exact hv _ _ _ (by simp [digestOf, hdec])
  unfold verifyCertificate
  simp only [this]

theorem verify_signedFilter {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope)
    (src : NodeID) (data : Runtime.Message) (sig : Signature)
    (h : (codec.dec data).isSome = true) :
    EnumeratedNetwork.verify crypto honest signed src data sig =
      EnumeratedNetwork.verify crypto honest (ProofBuilder.signedFilter codec signed)
        src data sig := by
  ext u
  have : EnumeratedNetwork.Envelope.mk src data ∈ ProofBuilder.signedFilter codec signed ↔
      EnumeratedNetwork.Envelope.mk src data ∈ signed := by
    simp only [ProofBuilder.signedFilter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨env, ⟨hm, _⟩, he⟩
      have : env = EnumeratedNetwork.Envelope.mk src data := by cases env; simpa using he
      subst this; exact hm
    · intro hm; exact ⟨_, ⟨hm, h⟩, rfl⟩
  simp only [EnumeratedNetwork.verify, this]

end ProgramHandleValidHelpers

open EphemeralVoteImplementation in
theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (hc : Codec.Invertible codec) :
    ProofBuilder.ProgramHandleValid EphemeralVoteImplementation.program
      EphemeralVoteImplementation.interface crypto codec Eq
      AbstractEphemeralVote.QueryEquivalence := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed time
  simp only [ProofBuilder.ProgramHandleValidAt, ProgramCodec.program,
    EphemeralVoteImplementation.program, EphemeralVoteImplementation.handle,
    Runtime.Input.atNodes]
  obtain ⟨sys0, env, ctx0, evt⟩ := inputb
  have hv : ∀ s d sig, (codec.dec d).isSome = true →
      node.params.dir.verifier (EnumeratedNetwork.verifyKey crypto honest signed) s d
          sig =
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
    refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
    · intro cert
      simp only [EnumeratedNetwork.procedures, interface, interfaceHelper,
          ProgramQuery.Input.atNodes, ProgramQuery.Cryptography.atNodes,
          checkCertificate, checkCertificateHelper]
      split_ifs
      · rfl
      · rw [verifyCertificate_verify _ hc _ _ _ _ _ hv]
    · intro check check' hc
      have : check = check' := by funext pf; ext u; cases u; exact hc pf
      subst this
      simp only [EnumeratedNetwork.procedures, interface, interfaceHelper,
          ProgramQuery.Input.atNodes, ProgramQuery.Cryptography.atNodes,
          checkSendableMessage, processNewVote]
      simp only [processNewVoteHelper_verify _ _ _ _ _ _ _ hv]
      rfl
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
  nodes : List (Option (EphemeralVoteImplementation.Node LazySignature))
  signed : Finset EnumeratedNetwork.Envelope
  deriving DecidableEq, Inhabited

noncomputable def PrivateAcceptHelper {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (pfcheck : EphemeralVoteAPI.CheckViewProofQ) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  let honest := EnumeratedNetwork.honestNodes priv.nodes
  let input : NodeRuntime.QueryInput LazySignature :=
    { sys :=
        { sign := EnumeratedNetwork.sign, verify := EnumeratedNetwork.verify crypto
           honest priv.signed, hash := crypto.hash },
      evt := .message msg sigs }
  id < priv.nodes.length ∧
  priv.nodes[id]!.isSome = true ∧
  (EphemeralVoteImplementation.processNewVote codec priv.nodes[id]!.get!
    input.sys.verify input.sys.hash (.message msg sigs) pfcheck).isSome = true

noncomputable def PrivateAccept {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (pfcheck : EphemeralVoteAPI.CheckViewProofQ) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  PrivateAcceptHelper crypto codec pfcheck priv id msg sigs

theorem privateAccept_equivalence {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) :
    AbstractEphemeralVote.AcceptEquivalence (PrivateAccept crypto codec) := by
  intro check check' priv id msg sigs heq
  have hc : check = check' := by funext pf; ext u; cases u; exact heq pf
  subst hc; rfl

noncomputable def voteRaw {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (data _d : Runtime.Message) : Runtime.Message :=
  open Classical in
  if h : ∃ raw, EphemeralVoteImplementation.digestOf crypto.hash codec raw = data then Classical.choose h
  else codec.enc (.retry 0)

def rawValue (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (raw : Runtime.Message) : ViewValue :=
  match codec.dec raw with
  | some (.rawVote v) => v
  | _ => none

noncomputable def decodeVoteAnyway {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (raw : Runtime.Message) (sigs : List Signature) :
    Option AbstractEphemeralVote.Vote :=
  let res := codec.dec raw
  match res with
  | some (.vote src data proof) =>
    if sigs.length = 1 then
      let sig := sigs[0]!
      match codec.dec data with
      | some (.rawDigest d) =>
        if EnumeratedNetwork.ValidSig crypto src data sig then
          let raw := voteRaw crypto codec data d
          some { src := src, raw := raw, val := rawValue codec raw,
                 proof := proof }
        else
          none
      | _ => none
    else
      none
  | _ => none

noncomputable def voteNewCertificateHelper {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (priv : Private)
    (id : NodeID) (src : NodeID) (raw : Runtime.Message)
    (sigs : List Signature) : List (NodeID × Signature) :=
  if id < priv.nodes.length ∧ priv.nodes[id]!.isSome = true ∧
    sigs.length = 1 then
    let ndata := priv.nodes[id]!.get!
    let data := EphemeralVoteImplementation.digestOf crypto.hash codec raw
    let vlist := if h : data ∈ ndata.voters then ndata.voters.get data h else []
    let nvotes := vlist.length
    let verify :=
        EnumeratedNetwork.verify crypto (AbstractEphemeralVote.seqHonest priv.nodes)
        priv.signed
    if src ∉ ndata.votes ∧ src < priv.nodes.length ∧
        verify src data sigs[0]! () = true ∧
        Quorum.supermajority priv.nodes.length (nvotes + 1) = true ∧
        (EphemeralVoteImplementation.preimage crypto.hash codec ndata
          data).isSome = true then
      vlist ++ [(src, sigs[0]!)]
    else
      []
  else
    []

noncomputable def voteNewCertificate {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (priv : Private)
    (id : NodeID) (src : NodeID) (raw : Runtime.Message)
    (sigs : List Signature) : List (NodeID × Signature) :=
  voteNewCertificateHelper crypto codec priv id src raw sigs

def interpretParams (nodes : List
        (Option (EphemeralVoteImplementation.Node LazySignature))) :
    AbstractEphemeralVote.Parameters :=
  let honest := AbstractEphemeralVote.seqHonest nodes
  let id := SeqUtil.find honest

  if id < nodes.length ∧ nodes[id]!.isSome = true then
    let node := nodes[id]!.get!
    { view := node.params.view }
  else
    { view := 0 }

noncomputable def privateCheckCertificate {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (priv : Private)
    (cert : ValueCertificate) : Option ViewValue :=
  let params := interpretParams priv.nodes
  if cert.view ≠ params.view then
    none
  else
    let scert : EphemeralVoteImplementation.Certificate :=
      { votedata := cert.votedata, voters := cert.voters }
    let honest := AbstractEphemeralVote.seqHonest priv.nodes
    let verify := EnumeratedNetwork.verify crypto honest priv.signed
    EphemeralVoteImplementation.verifyCertificate codec verify crypto.hash
        priv.nodes.length scert ()

theorem privateCheckCertificate_decodes {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (priv : Private) :
    AbstractEphemeralVote.CheckCertificateDecodes
      (privateCheckCertificate crypto codec) priv codec := by
  intro cert h
  cases hd : codec.dec cert.votedata with
  | some _ => rfl
  | none =>
    simp only [privateCheckCertificate,
        EphemeralVoteImplementation.verifyCertificate, hd] at h
    split_ifs at h <;> simp [RuntimeLibrary.futureNone] at h

noncomputable def validator {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) :
    AbstractEphemeralVote.PrivateCall Private :=
  { Accept := PrivateAccept crypto codec,
    decode := decodeVoteAnyway crypto codec,
    newCertificate := voteNewCertificate crypto codec,
    certx := privateCheckCertificate crypto codec }

abbrev Route (Nonce : Type) :=
  AbstractEphemeralVote.Route Private EphemeralVoteAPI.Parameters
    (EphemeralVoteImplementation.Node LazySignature)
      EphemeralVoteImplementation.Message
    Nonce Nat

def messageEventCreatedSet (evts : Finset EnumeratedNetwork.MessageEvent) : Finset Time :=
  evts.image (fun evt => evt.created)

noncomputable def pendingVotesBetween
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (dest : NodeID)
    (src : NodeID) : Finset EnumeratedNetwork.MessageEvent :=
  pendingm.filter (fun evt =>
    evt.src = src ∧ evt.dest = dest ∧ (codec.dec evt.msg).isSome = true ∧
      (match (codec.dec evt.msg).get! with | .vote .. => True | _ => False))

noncomputable def firstPendingVoteBetween {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (EphemeralVoteImplementation.Node LazySignature)))
    (dest : NodeID) (src : NodeID) : Option EnumeratedNetwork.MessageEvent :=
  let pending := pendingVotesBetween codec pendingm dest src
  if src < nodes.length ∧ nodes[src]!.isSome = true ∧
      nodes[src]!.get!.send.isSome = true ∧ pending.card > 0 then
    let created := Set_.min_ (messageEventCreatedSet pending)

    let data := EphemeralVoteImplementation.voteData crypto.hash codec
      nodes[src]!.get!.send.get!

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
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (dest : NodeID)
    (src : NodeID) : Finset EnumeratedNetwork.MessageEvent :=
  pendingm.filter (fun evt =>
    evt.src = src ∧ evt.dest = dest ∧ (codec.dec evt.msg).isSome = true ∧
      (match (codec.dec evt.msg).get! with | .retry .. => True | _ => False))

noncomputable def firstPendingRetryBetween
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (EphemeralVoteImplementation.Node LazySignature)))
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

noncomputable def honestDeadlineBetween {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (delay : Time) (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (EphemeralVoteImplementation.Node LazySignature)))
    (dest : NodeID) (src : NodeID) : Time :=
  if dest < nodes.length ∧ nodes[dest]!.isSome = true ∧
    (src ∈ nodes[dest]!.get!.votes ∨ nodes[dest]!.get!.cert.isSome = true) then
    0
  else
    let evt := firstPendingVoteBetween crypto codec pendingm nodes dest src
    if evt.isSome then
      evt.get!.created + delay + 1
    else
      let evt1 := firstPendingRetryBetween codec pendingm nodes src dest
      if evt1.isSome then
        evt1.get!.created + delay + delay + 2
      else
        0

noncomputable def honestDeadlineSet {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (delay : Time) (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (EphemeralVoteImplementation.Node LazySignature))) :
    Finset Time :=
  ((Finset.range nodes.length ×ˢ Finset.range nodes.length).filter (fun p =>
      nodes[p.1]!.isSome = true ∧ nodes[p.2]!.isSome = true)).image (fun p =>
    honestDeadlineBetween crypto codec delay pendingm nodes p.2 p.1)

noncomputable def TransmissionLive {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (nodes : List
        (Option (EphemeralVoteImplementation.Node LazySignature)))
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
  src ∈ nodes[dest]!.get!.votes ∨
  nodes[dest]!.get!.cert.isSome = true

noncomputable def AllHonestNodesTransmissionLive {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (nodes : List
        (Option (EphemeralVoteImplementation.Node LazySignature)))
    (pendingm : Finset EnumeratedNetwork.MessageEvent) : Prop :=
  ∀ src dest, TransmissionLive crypto codec nodes pendingm src dest

def SignedEnvelopeInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (env : EnumeratedNetwork.Envelope) : Prop :=
  env ∈ st.sched.signed ∧
  env.src < st.nodes.length ∧
  st.nodes[env.src]!.isSome = true
  →
  st.nodes[env.src]!.get!.send.isSome = true ∧
  env.msg = EphemeralVoteImplementation.voteData crypto.hash codec
    st.nodes[env.src]!.get!.send.get!

def SignedEnvelopesInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) : Prop :=
  ∀ env, SignedEnvelopeInvar crypto codec st env

def PendingVoteInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (evt : EnumeratedNetwork.MessageEvent) : Prop :=
  evt ∈ st.sched.pendingm ∧
  evt.src < st.nodes.length ∧ st.nodes[evt.src]!.isSome = true ∧
  evt.dest < st.nodes.length ∧ st.nodes[evt.dest]!.isSome = true ∧
  (codec.dec evt.msg).isSome = true
  →
  ((match (codec.dec evt.msg).get! with | .vote .. => True | _ => False) →
    st.nodes[evt.src]!.get!.send.isSome = true ∧
    (evt.msg = codec.enc (.vote evt.src
        (EphemeralVoteImplementation.voteData crypto.hash codec
          st.nodes[evt.src]!.get!.send.get!) none) ∨
      (st.nodes[evt.src]!.get!.vproof.isSome = true ∧
        evt.msg = codec.enc (.vote evt.src
          (EphemeralVoteImplementation.voteData crypto.hash codec
          st.nodes[evt.src]!.get!.send.get!)
          (some st.nodes[evt.src]!.get!.vproof.get!.1)))) ∧
    evt.sigs = [EphemeralVoteImplementation.voteData crypto.hash codec
      st.nodes[evt.src]!.get!.send.get!])

def PendingVotesInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) : Prop :=
  ∀ evt, PendingVoteInvar crypto codec st evt

def StableOk {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) : Prop :=
  AllHonestNodesTransmissionLive crypto codec st.nodes st.sched.pendingm ∧
  SignedEnvelopesInvar crypto codec st ∧
  PendingVotesInvar crypto codec st

def SendProofInvarAt
    (node : EphemeralVoteImplementation.Node LazySignature) : Prop :=
  node.send.isSome = true → node.vproof.isSome = true

def SendProofInvar (nodes : List
        (Option (EphemeralVoteImplementation.Node LazySignature))) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
    SendProofInvarAt nodes[id]!.get!

def SignedVoteInvar (st : EphemeralNetwork.State)
    (env1 env2 : EnumeratedNetwork.Envelope) : Prop :=
  env1 ∈ st.sched.signed ∧
  env2 ∈ st.sched.signed ∧
  env1.src = env2.src ∧
  env1.src < st.nodes.length ∧
  st.nodes[env1.src]!.isSome = true
  →
  env1.msg = env2.msg

def SignedVotesInvar (st : EphemeralNetwork.State) : Prop :=
  ∀ env1 env2, SignedVoteInvar st env1 env2

def signedBy (st : EphemeralNetwork.State) (id : NodeID) :
    Finset EnumeratedNetwork.Envelope :=
  st.sched.signed.filter (fun env => env.src = id)

noncomputable def chooseVote {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (signed : Finset EnumeratedNetwork.Envelope) (id : NodeID) : Option ViewValue :=
  if h : ∃ v : ViewValue,
      ({ src := id, msg := EphemeralVoteImplementation.voteData crypto.hash codec v } :
        EnumeratedNetwork.Envelope) ∈
        signed then
    some (Classical.choose h)
  else
    none

def RetiredOf {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (id : NodeID)
    (node : EphemeralVoteImplementation.Node LazySignature) : Prop :=
  node.send.isNone = true ∧ (chooseVote crypto codec (signedBy st id) id).isSome = true

def RetiredResetAt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (id : NodeID)
    (node : EphemeralVoteImplementation.Node LazySignature) : Prop :=
  RetiredOf crypto codec st id node → node.vproof.isNone = true ∧
    node.cert.isNone = true

def RetiredReset {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) : Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    RetiredResetAt crypto codec st id st.nodes[id]!.get!

def CertQuorumInvarAt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message) (id : NodeID)
    (node : EphemeralVoteImplementation.Node LazySignature) : Prop :=
  ∀ data, data ∈ node.voters →
    id ∈ EphemeralVoteImplementation.voterIDs (node.voters.get! data) →
    Quorum.supermajority node.params.size (node.voters.get! data).length =
      true →
    (EphemeralVoteImplementation.preimage crypto.hash codec node
      data).isSome = true →
    node.cert.isSome = true

theorem preimage_send (hash : Runtime.Hasher)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (node : EphemeralVoteImplementation.Node LazySignature) (v : ViewValue)
    (hdig : EphemeralVoteImplementation.DigOk hash codec node)
    (h : node.send = some v) :
    EphemeralVoteImplementation.preimage hash codec node
      (EphemeralVoteImplementation.voteData hash codec v) = some v := by
  rw [EphemeralVoteImplementation.preimage_eq_spec hdig]
  simp [EphemeralVoteImplementation.preimageSpec, h]

def CertQuorumInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) : Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    CertQuorumInvarAt crypto codec id st.nodes[id]!.get!

def CtxOk {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) : Prop :=
  SendProofInvar st.nodes ∧
  SignedVotesInvar st ∧
  RetiredReset crypto codec st ∧
  CertQuorumInvar crypto codec st

noncomputable def sendOf {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (id : NodeID)
    (node : EphemeralVoteImplementation.Node LazySignature) :
    Option ViewValue :=
  if node.send.isSome then
    node.send
  else
    chooseVote crypto codec (signedBy st id) id

noncomputable def interpretNodeHelper {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (id : NodeID)
    (node : EphemeralVoteImplementation.Node LazySignature) :
    AbstractEphemeralVote.Node :=
  let cert :=
    if node.cert.isSome then
      some (({ view := (interpretParams st.nodes).view,
                votedata := node.cert.get!.1.votedata,
                voters := node.cert.get!.1.voters } : ValueCertificate),
        node.cert.get!.2)
    else
      none
  { vproof := node.vproof, send := sendOf crypto codec st id node, recv := cert,
    retired := decide (RetiredOf crypto codec st id node) }

noncomputable def interpretNode {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (params : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (id : NodeID)
    (node : EphemeralVoteImplementation.Node LazySignature) :
    AbstractEphemeralVote.Node :=
  interpretNodeHelper crypto codec st id node

noncomputable def interpretDeadline {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (params : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) : Option Time :=
  let pstable := StableOk crypto codec st
  let nodes := ProofBuilder.interpretNodes (interpretNode crypto) codec params st
  let send0 := AbstractEphemeralVote.computeSend nodes
  if ¬ CtxOk crypto codec st then
    none
  else if AbstractEphemeralVote.AllDelivered nodes then
    none
  else if pstable ∧ send0.isSome = true ∧
        AbstractEphemeralVote.UnanimousSend nodes send0 then
    some (Set_.max_
        (honestDeadlineSet crypto codec st.sched.delay st.sched.pendingm st.nodes))
  else
    none

def interpretPrivate (st : EphemeralNetwork.State) : Private :=
  { nodes := st.nodes, signed := st.sched.signed }

noncomputable def interpretExtra {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (params : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) : AbstractEphemeralVote.ExtraState Private :=
  { params := interpretParams st.nodes,
    priv := interpretPrivate st,
    pstable := decide (StableOk crypto codec st),
    deadline := interpretDeadline crypto codec params st }

def SignedVote {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (id : NodeID) (v : ViewValue) : Prop :=
  ({ src := id, msg := EphemeralVoteImplementation.voteData crypto.hash codec v } :
        EnumeratedNetwork.Envelope) ∈
    st.sched.signed

noncomputable def nextPrivate {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (tr : EphemeralNetwork.Transition Nonce) :
    Private :=
  let st' := EnumeratedNetwork.nextState crypto
    addr ((EphemeralVoteImplementation.program).handle codec) st tr
  interpretPrivate st'

noncomputable def nextDeadline {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (params : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (tr : EphemeralNetwork.Transition Nonce) :
    Option Time :=
  let st' := EnumeratedNetwork.nextState crypto
    addr ((EphemeralVoteImplementation.program).handle codec) st tr
  interpretDeadline crypto codec params st'

noncomputable def ProtocolStable {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State)
    (tr : EphemeralNetwork.Transition Nonce) : Prop :=
  let st' := EnumeratedNetwork.nextState crypto
    addr ((EphemeralVoteImplementation.program).handle codec) st tr
  StableOk crypto codec st'

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (cparams : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) (tr : EphemeralNetwork.Transition Nonce) :
    AbstractEphemeralVote.ExtraTransition Private :=
  { priv := nextPrivate crypto addr codec st tr,
    deadline := nextDeadline crypto addr codec cparams st tr,
    pstable := decide (ProtocolStable crypto addr codec st tr) }

def PendingMessageInvar
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (evt : EnumeratedNetwork.MessageEvent) : Prop :=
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

def PendingMessagesInvar
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) : Prop :=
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

theorem no_firstPendingVoteBetween {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (dest : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec) (h2 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar crypto codec st)
    (h3 : (firstPendingVoteBetween crypto codec st.sched.pendingm st.nodes dest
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
      (EnumeratedNetwork.MessageEvent.mk evt.created evt.dest evt.src evt.msg evt.sigs) =
      evt := rfl
  rw [← hcr, ← hsigs] at h3
  rcases hmsg with hmsg | ⟨_, hmsg⟩
  · rw [← hmsg, heta] at h3
    simp [hevt] at h3
  · rw [← hmsg, heta] at h3
    simp only [hevt, h5, ite_true] at h3
    split_ifs at h3 <;> simp at h3

theorem no_firstPendingRetryBetween {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (dest : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec) (h2 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar crypto codec st)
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
      (EnumeratedNetwork.MessageEvent.mk evt.created evt.dest evt.src evt.msg evt.sigs) =
      evt := rfl
  rw [← hcr, ← hsigs, ← hmsg, heta] at h3
  simp [hevt] at h3

def voterPartition (size : Nat)
    (voters : List (NodeID × Signature)) : Partition.T :=
  Dafny.Seq.gen size (fun i : Fin size =>
    decide (i.val ∈ EphemeralVoteImplementation.voterIDs voters))

theorem voterPartition_spec (size : Nat) (voters : List (NodeID × Signature)) :
    size = (voterPartition size voters).length := by
  simp [voterPartition]

noncomputable def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (params : List (Option EphemeralVoteAPI.Parameters))
    (atask : AbstractEphemeralVote.Task) (st : EphemeralNetwork.State) :
    Nat × EphemeralNetwork.Task :=
  let ast := ProofBuilder.interpretStateExtra codec params (interpretExtra crypto)
    (interpretNode crypto) st
  let send := AbstractEphemeralVote.computeSend ast.nodes
  let hpart := AbstractEphemeralVote.seqHonest st.nodes
  let hsize := Partition.count hpart
  if StableOk crypto codec st ∧ send.isSome = true ∧ atask.dest < st.nodes.length ∧
      st.nodes[atask.dest]!.isSome = true then
    let data := EphemeralVoteImplementation.voteData crypto.hash codec send.get!
    let node := st.nodes[atask.dest]!.get!
    let voters := if h : data ∈ node.voters then node.voters.get data h else []
    let vpart := voterPartition st.nodes.length voters
    let hvpart := Partition.and_ hpart vpart
    let hvsize := Partition.count hvpart

    let left := if hvsize ≤ hsize then hsize - hvsize else 0
    let nhvpart := Partition.compl_ hvpart hpart
    let src := SeqUtil.find nhvpart
    let evt :=
        firstPendingVoteBetween crypto codec st.sched.pendingm st.nodes atask.dest src

    if evt.isSome then
      (left + left, .messageF evt.get!)
    else
      let evt1 := firstPendingRetryBetween codec st.sched.pendingm
          st.nodes src atask.dest
      if evt1.isSome then
        (left + left + 1, .messageF evt1.get!)
      else
        (0, .tickF)
  else
    (0, .tickF)

def NodeVotersInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : EphemeralNetwork.State) (data : Runtime.Message)
    (voters : List (NodeID × Signature)) : Prop :=
  ∀ i : Nat, i < voters.length →
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let verify := EnumeratedNetwork.verify crypto honest st.sched.signed
    let src := voters[i]!.1
    let sig := voters[i]!.2
    verify src data sig () = true ∧
    src < st.nodes.length

def NodeVotersCollectionInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) (st : EphemeralNetwork.State)
    (votes : Dafny.Map NodeID (Runtime.Message × Signature))
    (voters : Dafny.Map Runtime.Message (List (NodeID × Signature))) : Prop :=
  ∀ data, data ∈ voters →
    EphemeralVoteImplementation.voterIDs (voters.get! data) ⊆ votes.keys ∧
    Partition.count (voterPartition st.nodes.length (voters.get! data)) =
      (voters.get! data).length ∧
    NodeVotersInvar crypto st data (voters.get! data)

def NodeVotesInvar (votes : Dafny.Map NodeID (Runtime.Message × Signature))
    (voters : Dafny.Map Runtime.Message (List (NodeID × Signature))) : Prop :=
  ∀ src, src ∈ votes → (votes.get! src).1 ∈ voters ∧
    src ∈ EphemeralVoteImplementation.voterIDs (voters.get! (votes.get! src).1)

def NodeInvar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (id : NodeID)
    (node : EphemeralVoteImplementation.Node LazySignature) : Prop :=
  let params := interpretParams st.nodes

  node.params.view = params.view ∧
  node.params.size = st.nodes.length ∧
  node.params.id = id ∧
  (node.vproof.isNone = true → ∀ data, data ∈ node.voters →
    ¬ Quorum.supermajority node.params.size
      (node.voters.get! data).length = true) ∧
  (node.cert.isSome = true → node.vproof.isSome = true) ∧

  (node.send.isSome = true →
    ({ src := id,
        msg := EphemeralVoteImplementation.voteData crypto.hash codec
          node.send.get! } :
      EnumeratedNetwork.Envelope) ∈ st.sched.signed) ∧

  NodeVotesInvar node.votes node.voters ∧
  NodeVotersCollectionInvar crypto st node.votes node.voters ∧
  EphemeralVoteImplementation.DigOk crypto.hash codec node ∧
  node.params.dir.dir = (crypto.directory addr)

def NodesInvar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) : Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    NodeInvar crypto addr codec st id st.nodes[id]!.get!

def SignedRawInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) (env : EnumeratedNetwork.Envelope) : Prop :=
  env ∈ st.sched.signed ∧
  env.src < st.nodes.length ∧
  st.nodes[env.src]!.isSome = true
  →
  ∃ v, env.msg = EphemeralVoteImplementation.voteData crypto.hash codec v

def SignedRawsInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (st : EphemeralNetwork.State) : Prop :=
  ∀ env, SignedRawInvar crypto codec st env

def CRetiring {Nonce : Type} (st : EphemeralNetwork.State)
    (tr : EphemeralNetwork.Transition Nonce) : Prop :=
  match tr with
  | .local_ _ ctx l =>
    ctx.retire () = true ∧
        (match l with | .timeout time => time ≤ st.sched.time | _ => True)
  | .global _ => False

def InvarHelper {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (params : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) : Prop :=
  NodesInvar crypto addr codec st ∧
  SignedRawsInvar crypto codec st ∧
  PendingMessagesInvar codec st ∧
  Quorum.supermajority st.nodes.length
    (Partition.count (AbstractEphemeralVote.seqHonest st.nodes)) = true

def Invar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (params : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) : Prop :=
  InvarHelper crypto addr codec params st

def LeafInvar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (params : List (Option EphemeralVoteAPI.Parameters))
    (st : EphemeralNetwork.State) : Prop :=
  Invar crypto addr codec params st ∧ CtxOk crypto codec st

noncomputable def refinement {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) : Route Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra crypto,
    refn := interpretNode crypto,
    reftr := fun _ => interpretTransition crypto addr,
    measure := measure_,
    Invar := LeafInvar crypto addr }

def nodesSends (nodes : List
        (Option (EphemeralVoteImplementation.Node LazySignature))) :
    List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome then nodes[i].get!.send else none)

theorem nodesSends_spec (nodes : List
        (Option (EphemeralVoteImplementation.Node LazySignature))) :
    nodes.length = (nodesSends nodes).length := by
  simp [nodesSends]

end EphemeralRemoveNetwork
