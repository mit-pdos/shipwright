import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Lib4H.HSViewChangeVote.ViewChangeNetwork
import Lib4H.HSViewChangeVote.Spec
import Lib4H.HSViewChangeVote.Guards
import Framework.Link.AbstractProof
import Framework.Pbftaux.Spec.LibraryFacts
import Framework.Std.Lemmas

open Runtime (NodeID Time Event Signature Signer)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace HSViewChangeRemoveNetwork

noncomputable def systemInput {Nonce : Type}
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (inputb : Runtime.Input Buffer HSViewChangeVoteAPI.Context LazySignature) :
    Runtime.Input Buffer HSViewChangeVoteAPI.Context LazySignature :=
  let sys := EnumeratedNetwork.procedures crypto honest signed time
  { inputb with sys := sys }

noncomputable def idProcedures {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (time : Time) :
    NodeRuntime.Procedures Buffer LazySignature :=
  { sign := EnumeratedNetwork.sign, verify := EnumeratedNetwork.verify crypto honest signed,
    transmit := fun buf i msg sigs =>
      EnumeratedNetwork.transmit buf (EnumeratedNetwork.rankAddress (crypto.directory addr) i) msg sigs,
    clock := EnumeratedNetwork.clock time, hash := crypto.hash }

theorem transmitAll_id (dir : Runtime.Directory) (buf : Buffer)
    (msg : Runtime.Message) (sigs : List Runtime.Message) (num : NodeID) :
    RuntimeLibrary.transmitAll (fun buf i msg sigs =>
        EnumeratedNetwork.transmit buf (EnumeratedNetwork.rankAddress dir i) msg sigs)
        buf msg sigs num =
      buf ∪ Dafny.Set.ofFn num
        (fun id => ({ dest := EnumeratedNetwork.rankAddress dir id, msg := msg, sigs }
          : EnumeratedNetwork.Transmission)) := by
  induction num generalizing buf with
  | zero => unfold RuntimeLibrary.transmitAll; simp [Dafny.Set.ofFn]
  | succ k ih =>
    unfold RuntimeLibrary.transmitAll
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.succ_sub_one]
    rw [ih]
    simp [EnumeratedNetwork.transmit, Dafny.Set.ofFn, Finset.range_add_one,
        Finset.image_insert]

theorem handleHelper_congr {LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (node : HSViewChangeVoteImplementation.Node LazySig)
    (rt rt' : NodeRuntime.Input Buffer HSViewChangeVoteAPI.Context LazySig)
    (hS : rt.sys.sign = rt'.sys.sign) (hC : rt.sys.clock = rt'.sys.clock)
    (hE : rt.env = rt'.env) (hX : rt.ctx = rt'.ctx) (hN : rt.evt = rt'.evt)
    (hV : ∀ a b c, a < node.params.size →
      rt.sys.verify a b c () = rt'.sys.verify a b c ())
    (hT : ∀ buf msg sigs, RuntimeLibrary.transmitAll rt.sys.transmit buf msg
        sigs node.params.size =
      RuntimeLibrary.transmitAll rt'.sys.transmit buf msg sigs
        node.params.size) :
    HSViewChangeVoteImplementation.handleHelper codec node rt =
      HSViewChangeVoteImplementation.handleHelper codec node rt' := by
  obtain ⟨⟨sg, v, t, cl⟩, env, ctx, evt⟩ := rt
  obtain ⟨⟨sg', v', t', cl'⟩, env', ctx', evt'⟩ := rt'
  simp only at hS hC hE hX hN hV hT
  subst hS hC hE hX hN
  unfold HSViewChangeVoteImplementation.handleHelper
  rcases evt with _ | etime | ⟨emsg, esigs⟩
  · simp only [HSViewChangeVoteImplementation.relayEntry, hT]
  · simp only [hT]
  · simp only
    rcases hd : codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
    · rfl
    · rfl
    · simp only
      by_cases hs : src ≥ node.params.size
      · simp only [hs, ↓reduceIte]
      · simp only [hV src raw _ (Nat.lt_of_not_ge hs), hT,
          HSViewChangeVoteImplementation.relayEntry,
          HSViewChangeVoteImplementation.enterBy]
    · simp only [hT, HSViewChangeVoteImplementation.relayEntry,
        HSViewChangeVoteImplementation.enterBy]

theorem ite_params {Env LazySig : Type} (c : Prop) [Decidable c]
    (p : HSViewChangeVoteAPI.Parameters)
    (a b : HSViewChangeVoteImplementation.Node LazySig × Env)
    (ha : a.1.params = p) (hb : b.1.params = p) :
    (if c then a else b).1.params = p := by
  split <;> assumption

theorem handleHelper_params {Env LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (node : HSViewChangeVoteImplementation.Node LazySig)
    (rt : NodeRuntime.Input Env HSViewChangeVoteAPI.Context LazySig) :
    (HSViewChangeVoteImplementation.handleHelper codec node rt).1.params =
      node.params := by
  rcases he : rt.evt with _ | etime | ⟨emsg, esigs⟩
  · simp only [HSViewChangeVoteImplementation.handleHelper, he]
    rcases rt.ctx.interrupt () with ⟨p, v, o⟩ | _
    · dsimp only
      repeat' apply ite_params
      all_goals rfl
    · rfl
  · simp only [HSViewChangeVoteImplementation.handleHelper, he]
    repeat' apply ite_params
    all_goals rfl
  · simp only [HSViewChangeVoteImplementation.handleHelper, he]
    rcases codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
    · rfl
    · rfl
    · dsimp only
      repeat' apply ite_params
      all_goals try rfl
      rcases codec.dec raw with _ | ⟨pcert | _ | _⟩
      · rfl
      · dsimp only
        repeat' apply ite_params
        all_goals rfl
      · rfl
      · rfl
    · dsimp only
      repeat' apply ite_params
      all_goals rfl

theorem handle_procedures {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (env : Buffer) (ctx : HSViewChangeVoteAPI.Context) (evt : Event)
    (hdir : node.params.dir.dir = (crypto.directory addr))
    (hsz : node.params.dir.size = honest.length) :
    HSViewChangeVoteImplementation.handle codec node
        { sys := EnumeratedNetwork.procedures crypto honest signed time, env := env,
          ctx := ctx, evt := evt } =
      HSViewChangeVoteImplementation.handleHelper codec node
        { sys := idProcedures crypto addr honest signed time, env := env,
          ctx := ctx, evt := evt } := by
  have hn : node.params.size = honest.length := hsz
  simp only [HSViewChangeVoteImplementation.handle, Runtime.Input.atNodes]
  rw [EnumeratedNetwork.procedures_atNodes crypto honest signed time _ hdir.symm hsz]
  apply handleHelper_congr <;> try rfl
  · intro a b c ha
    simp only [EnumeratedNetwork.nodeProcedures, idProcedures,
      EnumeratedNetwork.nodeVerify_of_lt crypto honest signed (hn ▸ ha)]
  · intro buf msg sigs
    simp only [EnumeratedNetwork.nodeProcedures, idProcedures]
    rw [LibraryFacts.transmitAll_node _ _ _ _ _ le_rfl, transmitAll_id]
    congr 1
    refine Finset.image_congr fun id hid => ?_
    simp only [Finset.coe_range, Set.mem_Iio] at hid
    simp only [EnumeratedNetwork.address!_eq_rankAddress _ hid, hdir]

abbrev NodesAtDir {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (st : HSViewChangeNetwork.State) : Prop :=
  EnumeratedNetwork.NodesAtDirectory
    (fun n : HSViewChangeVoteImplementation.Node LazySignature => n.params.dir)
    crypto addr st

theorem handle_procedures_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (hD : NodesAtDir crypto addr st) (dest : Nat)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (hn : st.nodes[dest]! = some node) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) (env : Buffer) (ctx : HSViewChangeVoteAPI.Context)
    (evt : Event) : HSViewChangeVoteImplementation.handle codec node
        { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes) signed
            time, env := env, ctx := ctx, evt := evt } =
      HSViewChangeVoteImplementation.handleHelper codec node
        { sys := idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes) signed time,
          env := env, ctx := ctx, evt := evt } := by
  obtain ⟨hdir, hsz⟩ := hD dest node (honestNode_iff_getElem!.2 hn)
  exact handle_procedures crypto (addr := addr) codec node _ signed time env ctx evt hdir
    (by rw [hsz]; simp [EnumeratedNetwork.honestNodes])

def unwrapCert (pcert : Option (ValueCertificate × ViewValue)) :
    Option ValueCertificate :=
  if pcert.isSome then some pcert.get!.1 else none

def rawVote (pcert : Option (ValueCertificate × ViewValue)) :
    HSViewChangeVoteImplementation.Message :=
  HSViewChangeVoteImplementation.Message.rawVote (unwrapCert pcert)

theorem resolveFutures_pointwise {T : Type}
    (res : List (RuntimeLibrary.FutureOption T))
    (res' : List (RuntimeLibrary.FutureOption T))
    (h1 : res.length = res'.length)
    (h2 : ∀ i : Nat, i < res.length → res[i]! () = res'[i]! ()) :
    HSViewChangeVoteImplementation.resolveAllFutures res =
      HSViewChangeVoteImplementation.resolveAllFutures res' := by
  induction res generalizing res' with
  | nil =>
    cases res' with
    | nil => rfl
    | cons _ _ => simp at h1
  | cons f fs ih =>
    cases res' with
    | nil => simp at h1
    | cons g gs =>
      have hfs := ih gs (by simpa using h1) (fun i hi => by
        have := h2 (i+1) (by simp; omega)
        simpa using this)
      have h0 := h2 0 (by simp)
      simp at h0
      conv_lhs => rw [HSViewChangeVoteImplementation.resolveAllFutures]
      conv_rhs => rw [HSViewChangeVoteImplementation.resolveAllFutures]
      simp [hfs, h0]

theorem verifyCertificate_equivalent
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (verify : Verifier) (verify' : Verifier)
    (size : NodeID) (cert : HSViewChangeVoteImplementation.Certificate)
    (checkp : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (checkp' : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (h1 : AbstractHSViewChangeVote.CheckPrepareCertificateEquivalence
        checkp checkp') (h2 : ∀ i : Nat, i < cert.voters.length →
      cert.voters[i]!.1 < size →
      verify cert.voters[i]!.1 cert.voters[i]!.2.raw cert.voters[i]!.2.sig () =
        verify' cert.voters[i]!.1 cert.voters[i]!.2.raw
          cert.voters[i]!.2.sig ()) :
    HSViewChangeVoteImplementation.verifyCertificate checkp codec
      verify size cert () =
      HSViewChangeVoteImplementation.verifyCertificate checkp' codec verify'
        size cert () := by
  have hres : HSViewChangeVoteImplementation.resolveAllFutures
      (HSViewChangeVoteImplementation.asyncVerifyCertificateSigs checkp codec
          verify size cert) =
      HSViewChangeVoteImplementation.resolveAllFutures
      (HSViewChangeVoteImplementation.asyncVerifyCertificateSigs checkp' codec
          verify' size cert) := by
    apply resolveFutures_pointwise
    · simp [HSViewChangeVoteImplementation.asyncVerifyCertificateSigs]
    · intro i hi
      simp only [HSViewChangeVoteImplementation.asyncVerifyCertificateSigs_spec]
          at hi
      have hv := h2 i hi
      have hc := h1 (cert.voters[i]'hi).2.pcert.get!
      unfold AbstractHSViewChangeVote.CheckPrepareCertificateEquivalenceAt at hc
      rw [getElem!_pos cert.voters i hi] at hv
      unfold HSViewChangeVoteImplementation.asyncVerifyCertificateSigs
      rw [Dafny.Seq.getElem!_gen _ _ i hi, Dafny.Seq.getElem!_gen _ _ i hi]
      simp only [RuntimeLibrary.FutureOption.get_ite]
      split_ifs <;> simp_all
  unfold HSViewChangeVoteImplementation.verifyCertificate
  simp only [hres]

theorem decodeVoterRecords_raw
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) :
    ∀ (data : Codec.BytesT) r, HSViewChangeVoteImplementation.decodeVoterRecords
      codec data = some r →
      ∀ idx (h : idx < r.1.length), codec.dec (r.1[idx]'h).2.raw =
        some (.rawVote (r.1[idx]'h).2.pcert) := by
  intro data
  induction data using
    (measure (fun d : Codec.BytesT => d.size)).wf.induction with
  | _ data ih =>
  intro r hr idx hidx
  rw [HSViewChangeVoteImplementation.decodeVoterRecords] at hr
  split_ifs at hr with ha hb hc
  · simp at hr; subst hr; simp at hidx
  · simp only at hr
    split_ifs at hr with hd he
    split at hr
    next pcert hdec =>
      obtain ⟨r', hrest, hr⟩ := Option.map_eq_some_iff.mp hr
      subst hr
      cases idx with
      | zero => simpa using hdec
      | succ k =>
        simp
        apply ih _ _ r' hrest
        have h1 := ProtocolDefinitions.decodeNat_length_le (data.drop 1)
        have h2 := ProtocolDefinitions.decodeNat_length_le
            (StreamCodec.decodeNat (data.drop 1)).2
        have h3 := ProtocolDefinitions.decodeNat_length_le
          ((StreamCodec.decodeNat
            (StreamCodec.decodeNat (data.drop 1)).2).2.drop
            (StreamCodec.decodeNat (StreamCodec.decodeNat (data.drop 1)).2).1)
        show ByteArray.size _ < ByteArray.size data
        simp only [ByteArray.size_drop] at h1 h2 h3 ⊢
        omega
    · simp at hr

theorem verify_signedFilter {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (a : NodeID)
    (b : Runtime.Message) (c : Signature) (h : (codec.dec b).isSome = true) :
    EnumeratedNetwork.verify crypto honest signed a b c () =
      EnumeratedNetwork.verify crypto honest (ProofBuilder.signedFilter codec signed) a b
        c () := by
  have hm : EnumeratedNetwork.Envelope.mk a b ∈ signed ↔
      EnumeratedNetwork.Envelope.mk a b ∈ ProofBuilder.signedFilter codec signed := by
    simp only [ProofBuilder.signedFilter, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hx; exact ⟨_, ⟨hx, h⟩, rfl⟩
    · rintro ⟨⟨s, m⟩, ⟨hx, _⟩, he⟩
      simp only [EnumeratedNetwork.Envelope.mk.injEq] at he
      rw [he.1, he.2] at hx; exact hx
  simp only [EnumeratedNetwork.verify, hm]

theorem checkReceivedMessage_equivalent {Nonce LazySig : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (node : HSViewChangeVoteImplementation.Node LazySig) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (d : Runtime.Directory.Indexed)
    (input : NodeRuntime.QueryInput LazySig)
    (input' : NodeRuntime.QueryInput LazySig)
    (checkp : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (checkp' : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (h1 : AbstractHSViewChangeVote.CheckPrepareCertificateEquivalence
        checkp checkp') (h2 : input.sys.verify =
      d.verifier (EnumeratedNetwork.verifyKey crypto honest signed))
    (h3 : input'.sys.verify = d.verifier (EnumeratedNetwork.verifyKey crypto honest
        (ProofBuilder.signedFilter codec signed))) :
    ∀ pf, HSViewChangeVoteImplementation.checkReceivedMessageHelper codec node
        input checkp pf () =
        HSViewChangeVoteImplementation.checkReceivedMessageHelper codec node
          input' checkp' pf () := by
  intro pf
  unfold HSViewChangeVoteImplementation.checkReceivedMessageHelper
    HSViewChangeVoteImplementation.decodeCertificate
  simp only
  cases hr : HSViewChangeVoteImplementation.decodeVoterRecords codec pf with
  | none => rfl
  | some r =>
    apply verifyCertificate_equivalent _ _ _ _ _ _ _ h1
    intro i hi _
    simp only at hi
    have hraw := decodeVoterRecords_raw codec pf r hr i hi
    rw [getElem!_pos _ i hi, h2, h3]
    exact EnumeratedNetwork.atNodes_verify_congr crypto honest _ _ d _ _ _ (fun src =>
      verify_signedFilter crypto codec honest signed src _ _ (by simp [hraw]))

theorem interfaceHelper_congr {LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (node : HSViewChangeVoteImplementation.Node LazySig)
    (input input' : NodeRuntime.QueryInput LazySig)
    (hS : input.sys.sign = input'.sys.sign) (hE : input.evt = input'.evt)
    (hH : input.sys.hash = input'.sys.hash)
    (hV : ∀ a, a < node.params.size →
      input.sys.verify a = input'.sys.verify a) :
    HSViewChangeVoteImplementation.interfaceHelper codec node input =
      HSViewChangeVoteImplementation.interfaceHelper codec node input' := by
  obtain ⟨⟨sg, v, hh⟩, evt⟩ := input
  obtain ⟨⟨sg', v', hh'⟩, evt'⟩ := input'
  simp only at hS hE hV hH
  subst hS hE hH
  have hsend : HSViewChangeVoteImplementation.checkSendableMessage codec node
      ⟨⟨sg, v, hh⟩, evt⟩ = HSViewChangeVoteImplementation.checkSendableMessage codec
        node ⟨⟨sg, v', hh⟩, evt⟩ := by
    funext cp cv
    simp only [HSViewChangeVoteImplementation.checkSendableMessage,
      HSViewChangeVoteImplementation.checkSendableMessageHelper]
    rcases evt with _ | _ | ⟨emsg, esigs⟩
    · rfl
    · rfl
    · simp only
      rcases codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
      · rfl
      · rfl
      · simp only
        rcases codec.dec raw with _ | ⟨pcert | _ | _⟩
        · rfl
        · by_cases hs : src < node.params.size
          · simp only [hV src hs]
          · simp only [hs, decide_false, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
        · rfl
        · rfl
      · rfl
  have henter : HSViewChangeVoteImplementation.checkEnterView codec node
      ⟨⟨sg, v, hh⟩, evt⟩ = HSViewChangeVoteImplementation.checkEnterView codec
        node ⟨⟨sg, v', hh⟩, evt⟩ := by
    funext cp cv
    simp only [HSViewChangeVoteImplementation.checkEnterView,
      HSViewChangeVoteImplementation.checkEnterViewHelper]
    rcases evt with _ | _ | ⟨emsg, esigs⟩
    · rfl
    · rfl
    · simp only
      split
      · rcases codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
        · rfl
        · rfl
        · simp only
          rcases codec.dec raw with _ | ⟨pcert | _ | _⟩
          · rfl
          · by_cases hs : src < node.params.size
            · simp only [hV src hs]
            · simp only [hs, decide_false, Bool.and_false, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
          · rfl
          · rfl
        · rfl
      · rfl
  have hrecv : HSViewChangeVoteImplementation.checkReceivedMessage codec node
      ⟨⟨sg, v, hh⟩, evt⟩ = HSViewChangeVoteImplementation.checkReceivedMessage codec
        node ⟨⟨sg, v', hh⟩, evt⟩ := by
    funext cp pf; ext u : 2
    cases u
    simp only [HSViewChangeVoteImplementation.checkReceivedMessage,
      HSViewChangeVoteImplementation.checkReceivedMessageHelper]
    rcases HSViewChangeVoteImplementation.decodeCertificate codec pf with _ | c
    · rfl
    · apply verifyCertificate_equivalent _ _ _ _ _ _ _ (fun _ => rfl)
      intro i _ hs
      simp only [hV _ hs]
  simp only [HSViewChangeVoteImplementation.interfaceHelper, hsend, henter, hrecv]
  rfl

theorem interface_procedures {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (sign : Signer LazySignature) (evt : Event)
    (hdir : node.params.dir.dir = (crypto.directory addr))
    (hsz : node.params.dir.size = honest.length) :
    HSViewChangeVoteImplementation.interface codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verifyKey crypto honest signed, hash := crypto.hash },
          evt := evt } =
      HSViewChangeVoteImplementation.interfaceHelper codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verify crypto honest signed, hash := crypto.hash },
          evt := evt } := by
  have hn : node.params.size = honest.length := hsz
  simp only [HSViewChangeVoteImplementation.interface, ProgramQuery.Input.atNodes,
    ProgramQuery.Cryptography.atNodes]
  rw [EnumeratedNetwork.verifier_verifyKey crypto honest signed _ hdir.symm hsz]
  apply interfaceHelper_congr <;> try rfl
  intro a ha
  exact EnumeratedNetwork.nodeVerify_of_lt crypto honest signed (hn ▸ ha)

theorem interface_procedures_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (hD : NodesAtDir crypto addr st) (id : Nat)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (hn : st.nodes[id]! = some node) (signed : Finset EnumeratedNetwork.Envelope)
    (sign : Signer LazySignature) (evt : Event) :
    HSViewChangeVoteImplementation.interface codec node
        { sys := { sign := sign, verify := EnumeratedNetwork.verifyKey crypto
                     (EnumeratedNetwork.honestNodes st.nodes) signed, hash := crypto.hash },
          evt := evt } =
      HSViewChangeVoteImplementation.interfaceHelper codec node
        { sys := { sign := sign, verify := EnumeratedNetwork.verify crypto
                     (EnumeratedNetwork.honestNodes st.nodes) signed, hash := crypto.hash },
          evt := evt } := by
  obtain ⟨hdir, hsz⟩ := hD id node (honestNode_iff_getElem!.2 hn)
  exact interface_procedures crypto (addr := addr) codec node _ signed sign evt hdir
    (by rw [hsz]; simp [EnumeratedNetwork.honestNodes])

theorem nodesAtDir_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (hD : NodesAtDir crypto addr st) : NodesAtDir crypto addr (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr) :=
  EnumeratedNetwork.NodesAtDirectory.nextState _ (fun n input => by
    simp only [HSViewChangeVoteImplementation.program,
      HSViewChangeVoteImplementation.handle, handleHelper_params]) hD tr

noncomputable def voterPartition (size : Nat)
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record)) :
      Partition.T :=
  Dafny.Seq.gen size (fun i : Fin size =>
    decide (i.val ∈ HSViewChangeVoteImplementation.voterIDs voters))

theorem voterPartition_spec (size : Nat)
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record)) :
    size = (voterPartition size voters).length := by
  simp [voterPartition]

theorem count_eq_card (part : Partition.T) : Partition.count part =
      ((Finset.range part.length).filter (fun i => part[i]! = true)).card := by
  induction part with
  | nil => simp [Partition.count_nil]
  | cons a l ih =>
    rw [Partition.count_cons, ih, Finset.card_filter, Finset.card_filter,
      List.length_cons, Finset.sum_range_succ']
    simp
    omega

theorem voterPartition_count (size : NodeID)
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record))
    (h : ∀ i : Nat, i < voters.length → voters[i]!.1 < size) :
    Partition.count (voterPartition size voters) =
      (HSViewChangeVoteImplementation.voterIDs voters).card := by
  rw [count_eq_card]
  congr 1
  ext x
  simp only [voterPartition, Dafny.Seq.length_gen, Finset.mem_filter,
      Finset.mem_range]
  constructor
  · rintro ⟨hx, hv⟩
    rw [Dafny.Seq.getElem!_gen _ _ x hx] at hv
    simpa using hv
  · intro hx
    have hlt : x < size := by
      simp only [HSViewChangeVoteImplementation.voterIDs, Dafny.Set.mem_ofFn]
          at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact h i hi
    refine ⟨hlt, ?_⟩
    rw [Dafny.Seq.getElem!_gen _ _ x hlt]
    simpa using hx

structure Private where
  nodes : List (Option (HSViewChangeVoteImplementation.Node Runtime.Message))
  signed : Finset EnumeratedNetwork.Envelope

noncomputable def ExtractPrepareCertificateVoterOk {Nonce : Type}
    (crypto : Cryptosystem Nonce) (priv : Private) (pcertx : ValueCertificate →
        Option ViewValue)
    (cert : HSViewChangeVoteImplementation.Certificate) (idx : Nat) : Prop :=
  let honest := EnumeratedNetwork.honestNodes priv.nodes
  let verify := EnumeratedNetwork.verify crypto honest priv.signed

  idx < cert.voters.length
  →
  let voter := cert.voters[idx]!
  voter.1 < priv.nodes.length ∧
  verify voter.1 voter.2.raw voter.2.sig () ∧
  (voter.2.pcert.isSome → (pcertx voter.2.pcert.get!).isSome)

def ExtractPrepareCertificateAllVotersOk {Nonce : Type}
    (crypto : Cryptosystem Nonce) (priv : Private) (pcertx : ValueCertificate →
        Option ViewValue)
    (cert : HSViewChangeVoteImplementation.Certificate) : Prop :=
  ∀ idx : Nat, ExtractPrepareCertificateVoterOk crypto priv pcertx cert idx

noncomputable def extractPrepareCertificateHelper {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) (priv : Private)
    (pcertx : ValueCertificate → Option ViewValue) (vproof : ViewProof) :
    Option (Option ValueCertificate) :=
  let ocert := HSViewChangeVoteImplementation.decodeCertificate codec vproof
  if ocert.isNone then
    none
  else
    let cert := ocert.get!
    let idx := HSViewChangeVoteImplementation.greatestCertificateIndex
        priv.nodes.length cert.voters
    if ¬ Quorum.supermajority priv.nodes.length
        (HSViewChangeVoteImplementation.voterIDs cert.voters).card then
      none
    else if idx ≥ cert.voters.length then
      none
    else
      let voter := cert.voters[idx]!
      let oval := codec.dec voter.2.raw
      if ExtractPrepareCertificateAllVotersOk crypto priv pcertx cert ∧
          oval.isSome ∧
          (match oval with | some (.rawVote _) => True | _ => False) then
        some voter.2.pcert
      else
        none

noncomputable def extractPrepareCertificate {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) (priv : Private)
    (pcertx : (ValueCertificate → Option ViewValue)) (vproof : ViewProof) :
    Option (Option ValueCertificate) :=
  extractPrepareCertificateHelper crypto codec priv pcertx vproof

def interpretPrivate
    (nodes : List (Option (HSViewChangeVoteImplementation.Node Runtime.Message)))
    (signed : Finset EnumeratedNetwork.Envelope) : Private :=
  { nodes := nodes, signed := signed }

theorem init_no_view_certificate {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (pcertx : ValueCertificate →
        Option ViewValue) (vproof : ViewProof) (h1 : st.sched.signed.card = 0)
    (h2 : Quorum.supermajority st.nodes.length
      (Partition.count (AbstractHSViewChangeVote.seqHonest st.nodes))) :
    (extractPrepareCertificate crypto codec
      (interpretPrivate st.nodes st.sched.signed) pcertx vproof).isNone := by
  have hsig : st.sched.signed = ∅ := Finset.card_eq_zero.1 h1
  show (extractPrepareCertificateHelper crypto codec _ pcertx vproof).isNone
  unfold extractPrepareCertificateHelper
  simp only
  split_ifs with ha hb hc hd <;> try rfl
  exfalso
  obtain ⟨hall, -⟩ := hd
  simp only [interpretPrivate] at hb hall
  set cert := (HSViewChangeVoteImplementation.decodeCertificate codec vproof).get!
  have hvoter : ∀ x ∈ HSViewChangeVoteImplementation.voterIDs cert.voters,
      x < st.nodes.length ∧
        (AbstractHSViewChangeVote.seqHonest st.nodes)[x]! = false := by
    intro x hx
    simp only [HSViewChangeVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hok := hall i hi
    simp only at hok
    obtain ⟨hlt, hver, -⟩ := hok
    refine ⟨hlt, ?_⟩
    simp only [EnumeratedNetwork.verify, hsig, Finset.notMem_empty, decide_eq_true_eq]
        at hver
    have := hver.2
    simp only [EnumeratedNetwork.honestNodes, AbstractHSViewChangeVote.seqHonest,
        EnumeratedNetwork.honestNodes] at this ⊢
    simp only [List.length_map, imp_false, not_and] at this
    have := this hlt
    simpa using this
  rw [count_eq_card, ← AbstractHSViewChangeVote.seqHonest_spec] at h2
  set H := (Finset.range st.nodes.length).filter
    (fun i => (AbstractHSViewChangeVote.seqHonest st.nodes)[i]! = true) with hH
  have hsub : HSViewChangeVoteImplementation.voterIDs cert.voters ⊆
      Finset.range st.nodes.length \ H := by
    intro x hx
    have := hvoter x hx
    rw [Finset.mem_sdiff, hH, Finset.mem_filter, Finset.mem_range]
    exact ⟨this.1, fun h => by rw [this.2] at h; exact Bool.false_ne_true h.2⟩
  have hcard := Finset.card_le_card hsub
  have hHs : H ⊆ Finset.range st.nodes.length := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hHs, Finset.card_range] at hcard
  simp only [Quorum.supermajority, decide_eq_true_eq] at h2 hb
  omega

theorem ite_env_split {N : Type} (c : Prop) [Decidable c] (env : Buffer)
    (a b a0 b0 : N × Buffer) (ha : a = (a0.1, env ∪ a0.2))
    (hb : b = (b0.1, env ∪ b0.2)) : (if c then a else b) =
      ((if c then a0 else b0).1, env ∪ (if c then a0 else b0).2) := by
  split <;> assumption

theorem relayEntry_env_split
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (old new : HSViewChangeVoteImplementation.Node LazySignature)
    (d : Runtime.Directory.Indexed) (env : Buffer) :
    HSViewChangeVoteImplementation.relayEntry codec old new
        (d.transmitter EnumeratedNetwork.transmit) env =
      env ∪ HSViewChangeVoteImplementation.relayEntry codec old new
        (d.transmitter EnumeratedNetwork.transmit) ∅ := by
  unfold HSViewChangeVoteImplementation.relayEntry
  split
  · split
    · exact LibraryFacts.transmitAll_transmitter_union d env _ _ _
    · simp
  · simp

theorem handle_env_split {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (d : Runtime.Directory.Indexed)
    (rt : NodeRuntime.Input Buffer HSViewChangeVoteAPI.Context LazySignature)
    (hT : rt.sys.transmit = d.transmitter EnumeratedNetwork.transmit) :
    HSViewChangeVoteImplementation.handleHelper codec node rt =
      ((HSViewChangeVoteImplementation.handleHelper codec node
        { rt with env := ∅ }).1, rt.env ∪
          (HSViewChangeVoteImplementation.handleHelper codec node
            { rt with env := ∅ }).2) := by
  obtain ⟨sys, env, ctx, evt⟩ := rt
  simp only at hT
  unfold HSViewChangeVoteImplementation.handleHelper
  rcases evt with _ | etime | ⟨emsg, esigs⟩
  · simp only [hT]
    split <;> (try split_ifs) <;> (try rw [relayEntry_env_split codec _ _ d env]) <;> simp
  · simp only [hT, LibraryFacts.transmitAll_transmitter_union d env]
    repeat' apply ite_env_split
    all_goals first
      | exact Prod.ext rfl (Finset.union_empty _).symm
      | exact Prod.ext rfl rfl
  · simp only
    rcases hd : codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
    · simp
    · simp
    · simp only
      rcases hr : codec.dec raw with _ | ⟨pcert | _ | _⟩
      · simp
      · simp only [hT, LibraryFacts.transmitAll_transmitter_union d env]
        by_cases c1 : src ∈ node.votes
        · simp only [c1, ite_true, Finset.union_empty]
        by_cases c2 : src ≥ node.params.size
        · simp only [c1, c2, ite_true, ite_false, Finset.union_empty]
        by_cases c3 : esigs.length ≠ 1
        · simp only [c1, c2, ne_eq, c3, not_false_eq_true, ite_true, ite_false,
            Finset.union_empty]
        simp only [c1, c2, c3, ite_false]
        rw [relayEntry_env_split codec _ _ d env]
        simp only [LibraryFacts.transmitAll_transmitter_union d (env ∪ _),
          LibraryFacts.transmitAll_transmitter_union d
            (HSViewChangeVoteImplementation.relayEntry _ _ _ _ ∅)]
        repeat' apply ite_env_split
        all_goals first
          | exact Prod.ext rfl (Finset.union_empty _).symm
          | exact Prod.ext rfl rfl
          | (refine Prod.ext rfl ?_; simp only [Finset.union_assoc])
      · simp
      · simp
    · simp only [hT]
      split_ifs <;> (try rw [relayEntry_env_split codec _ _ d env]) <;> simp

theorem ite_encoding_valid {N : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (c : Prop) [Decidable c] (a b : N × Buffer)
    (ha : ProofBuilder.TransmissionEncodingValidBuffer codec a.2)
    (hb : ProofBuilder.TransmissionEncodingValidBuffer codec b.2) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (if c then a else b).2 := by
  split <;> assumption

theorem broadcast_encoding_valid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (d : Runtime.Directory.Indexed) (n : Nat)
    (m r : HSViewChangeVoteImplementation.Message) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (RuntimeLibrary.transmitAll
        (d.transmitter EnumeratedNetwork.transmit)
        ∅ (codec.enc m) [EnumeratedNetwork.sign (codec.enc r)] n) := by
  intro tx htx
  obtain ⟨hm, hs⟩ :=
    LibraryFacts.transmitAll_transmitter_mem d _ _ n tx htx
  refine ⟨⟨_, hm.symm⟩, ?_⟩
  intro i hi
  simp only [hs, List.length_cons, List.length_nil] at hi
  have : i = 0 := by omega
  subst this
  simp only [hs, List.getElem_singleton, EnumeratedNetwork.sign]
  exact ⟨_, rfl⟩

theorem empty_encoding_valid
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) :
    ProofBuilder.TransmissionEncodingValidBuffer codec ∅ := by
  intro tx htx
  simp at htx

theorem union_encoding_valid
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) (a b : Buffer)
    (ha : ProofBuilder.TransmissionEncodingValidBuffer codec a)
    (hb : ProofBuilder.TransmissionEncodingValidBuffer codec b) :
    ProofBuilder.TransmissionEncodingValidBuffer codec (a ∪ b) := by
  intro tx htx
  rcases Finset.mem_union.1 htx with h | h
  exacts [ha tx h, hb tx h]

theorem unsigned_encoding_valid
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (d : Runtime.Directory.Indexed) (n : Nat)
    (m : HSViewChangeVoteImplementation.Message) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (RuntimeLibrary.transmitAll
        (d.transmitter EnumeratedNetwork.transmit) ∅ (codec.enc m) [] n) := by
  intro tx htx
  obtain ⟨hm, hs⟩ :=
    LibraryFacts.transmitAll_transmitter_mem d _ _ n tx htx
  refine ⟨⟨_, hm.symm⟩, ?_⟩
  intro i hi
  simp [hs] at hi

theorem relay_encoding_valid
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (old new : HSViewChangeVoteImplementation.Node LazySignature)
    (d : Runtime.Directory.Indexed) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (HSViewChangeVoteImplementation.relayEntry codec old new
        (d.transmitter EnumeratedNetwork.transmit) ∅) := by
  unfold HSViewChangeVoteImplementation.relayEntry
  split
  · split
    · exact unsigned_encoding_valid codec d _ _
    · exact empty_encoding_valid codec
  · exact empty_encoding_valid codec

theorem handle_encoding_valid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (d : Runtime.Directory.Indexed)
    (rt : NodeRuntime.Input Buffer HSViewChangeVoteAPI.Context LazySignature)
    (hT : rt.sys.transmit = d.transmitter EnumeratedNetwork.transmit)
    (hS : rt.sys.sign = EnumeratedNetwork.sign)
    (hE : rt.env = ∅) : ProofBuilder.TransmissionEncodingValidBuffer codec
      (HSViewChangeVoteImplementation.handleHelper codec node rt).2 := by
  obtain ⟨sys, env, ctx, evt⟩ := rt
  simp only at hT hS hE
  subst hE
  unfold HSViewChangeVoteImplementation.handleHelper
  rcases evt with _ | etime | ⟨emsg, esigs⟩
  · simp only [hT]
    split <;> (try split_ifs) <;> first
      | exact empty_encoding_valid codec
      | exact relay_encoding_valid codec _ _ d
  · simp only [hT, hS]
    repeat' apply ite_encoding_valid
    all_goals first
      | exact empty_encoding_valid codec
      | exact broadcast_encoding_valid crypto codec d _ _ _
  · simp only
    rcases hd : codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
    · exact empty_encoding_valid codec
    · exact empty_encoding_valid codec
    · simp only
      rcases hr : codec.dec raw with _ | ⟨pcert | _ | _⟩
      · simp only
        repeat' apply ite_encoding_valid
        all_goals exact empty_encoding_valid codec
      · simp only [hT, hS]
        repeat' apply ite_encoding_valid
        all_goals first
          | exact empty_encoding_valid codec
          | exact relay_encoding_valid codec _ _ d
          | (rw [LibraryFacts.transmitAll_transmitter_union d]
             exact union_encoding_valid codec _ _
              (relay_encoding_valid codec _ _ d)
              (broadcast_encoding_valid crypto codec d _ _ _))
      · simp only
        repeat' apply ite_encoding_valid
        all_goals exact empty_encoding_valid codec
      · simp only
        repeat' apply ite_encoding_valid
        all_goals exact empty_encoding_valid codec
    · simp only [hT]
      split_ifs <;> first
        | exact empty_encoding_valid codec
        | exact relay_encoding_valid codec _ _ d
theorem handle_verify_eq
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (rt : NodeRuntime.Input Buffer HSViewChangeVoteAPI.Context
        LazySignature) (verify : Verifier)
    (hv : ∀ a b c, (codec.dec b).isSome = true → rt.sys.verify a b c () =
        verify a b c ()) :
    HSViewChangeVoteImplementation.handleHelper codec node rt =
      HSViewChangeVoteImplementation.handleHelper codec node
        { rt with sys := { rt.sys with verify := verify } } := by
  obtain ⟨sys, env, ctx, evt⟩ := rt
  simp only at hv
  unfold HSViewChangeVoteImplementation.handleHelper
  rcases evt with _ | etime | ⟨emsg, esigs⟩
  · rfl
  · rfl
  · simp only
    rcases hd : codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
    · rfl
    · rfl
    · simp only
      rcases hr : codec.dec raw with _ | ⟨pcert | _ | _⟩
      · rfl
      · simp only [hv src raw esigs[0]! (by simp [hr])]
      · rfl

      · rfl
    · rfl
theorem query_filter_equivalence {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (sign : Signer LazySignature) (evt : Event) :
    AbstractHSViewChangeVote.QueryEquivalence
      (HSViewChangeVoteImplementation.interface codec node
        { sys :=
            { sign := sign, verify := EnumeratedNetwork.verifyKey crypto honest signed, hash := crypto.hash },
            evt := evt })
      (HSViewChangeVoteImplementation.interface codec node
        (ProgramQuery.Input.mk (ProgramQuery.Cryptography.mk sign
          (EnumeratedNetwork.verifyKey crypto honest
              (ProofBuilder.signedFilter codec signed)) crypto.hash) evt)) := by
  have hv : ∀ a b c, (codec.dec b).isSome = true →
      node.params.dir.verifier (EnumeratedNetwork.verifyKey crypto honest signed) a b c
          () =
        node.params.dir.verifier (EnumeratedNetwork.verifyKey crypto honest
          (ProofBuilder.signedFilter codec signed)) a b c () :=
    fun a b c hb => EnumeratedNetwork.atNodes_verify_congr crypto honest _ _ _ a b c
      (fun src => verify_signedFilter crypto codec honest signed src b c hb)
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, ?_⟩
  · intro cp cp' cv cv' ⟨hcp, hcv⟩
    simp only [HSViewChangeVoteImplementation.interface,
      HSViewChangeVoteImplementation.interfaceHelper, ProgramQuery.Input.atNodes,
      ProgramQuery.Cryptography.atNodes,
      HSViewChangeVoteImplementation.checkEnterView,
        HSViewChangeVoteImplementation.checkEnterViewHelper]
    rcases evt with _ | _ | ⟨emsg, esigs⟩
    · rfl
    · rfl
    · simp only
      split
      · rcases hd : codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
        · rfl
        · rfl
        · simp only
          rcases hr : codec.dec raw with _ | ⟨pcert | _ | _⟩
          · rfl
          · have hcv' : cv proof () = cv' proof () := hcv proof
            simp only [hv src raw _ (by simp [hr]), Runtime.Future.force_ite, hcv']
          · rfl
          · rfl
        · have hcv' : cv proof () = cv' proof () := hcv proof
          first | simp only [hcv'] | simp [hcv', Runtime.Future.force]
      · rfl
  · intro cp cp' cv cv' ⟨hcp, hcv⟩
    simp only [HSViewChangeVoteImplementation.interface,
      HSViewChangeVoteImplementation.interfaceHelper, ProgramQuery.Input.atNodes,
      ProgramQuery.Cryptography.atNodes,
      HSViewChangeVoteImplementation.checkSendableMessage,
      HSViewChangeVoteImplementation.checkSendableMessageHelper]
    rcases evt with _ | _ | ⟨emsg, esigs⟩
    · rfl
    · rfl
    · simp only
      rcases hd : codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
      · rfl
      · rfl
      · simp only
        rcases hr : codec.dec raw with _ | ⟨pcert | _ | _⟩
        · rfl
        · have hcv' : cv proof () = cv' proof () := hcv proof
          rcases pcert with _ | pc
          · simp only [hv src raw _ (by simp [hr]), Runtime.Future.force_ite, hcv',
              Option.isSome_none, Bool.false_eq_true, ite_false]
          · have hcp' : cp pc () = cp' pc () := hcp pc
            simp only [hv src raw _ (by simp [hr]), Runtime.Future.force_ite, hcv', hcp',
              Option.isSome_some, Option.get!_some, ite_true]
        · rfl
        · rfl
      · rfl
  · intro cp cp' hcp pf
    exact checkReceivedMessage_equivalent crypto codec node honest signed
        node.params.dir _ _ cp cp' hcp rfl rfl pf

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) :
    ProofBuilder.ProgramHandleValid HSViewChangeVoteImplementation.program
      HSViewChangeVoteImplementation.interface crypto codec Eq
      AbstractHSViewChangeVote.QueryEquivalence := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed time
  simp only [ProofBuilder.ProgramHandleValidAt, ProgramCodec.program,
    HSViewChangeVoteImplementation.program, HSViewChangeVoteImplementation.handle]
  refine ⟨?_, ?_, ?_, nofun, ?_⟩
  · exact handle_env_split crypto codec node node.params.dir _ rfl
  · exact handle_encoding_valid crypto codec node node.params.dir _ rfl rfl rfl
  · exact handle_verify_eq codec node _ _
      (fun a b c hb => EnumeratedNetwork.atNodes_verify_congr crypto honest _ _ _ a b c
        (fun src => verify_signedFilter crypto codec honest signed src b c hb))
  · exact query_filter_equivalence crypto codec honest signed node _ _

def CheckAuthentic (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (raw : Runtime.Message) (pcert : Option ValueCertificate) : Prop :=
  raw = codec.enc (HSViewChangeVoteImplementation.Message.rawVote pcert)

noncomputable def decodeVoteAnyway {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (raw : Runtime.Message) (sigs : List Signature) :
    Option AbstractHSViewChangeVote.Vote :=
  let res := codec.dec raw
  match res with
  | some (.vote src raw proof) =>
    if sigs.length = 1 then
      if EnumeratedNetwork.ValidSig crypto src raw sigs[0]! ∧ (codec.dec raw).isSome ∧
          (match codec.dec
              raw with | some (.rawVote _) => True | _ => False) then
        let pcert := match codec.dec raw with
          | some (.rawVote pcert) => pcert
          | _ => none
        some { src := src, raw := raw, pcert := pcert, proof := proof }
      else
        none
    else
      none
  | _ => none

noncomputable def voteNewCertificateHelper
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (ccheck : ValueCertificate → RuntimeLibrary.FutureOption ViewValue)
    (priv : Private) (id : NodeID) (src : NodeID)
    (data : Runtime.Message) (sigs : List Signature) : Option ViewValue :=
  if id < priv.nodes.length ∧ priv.nodes[id]!.isSome ∧ src < priv.nodes.length ∧
      sigs.length = 1 ∧ (codec.dec data).isSome ∧
      (match codec.dec data with | some (.rawVote _) => True | _ => False) then
    let ndata := priv.nodes[id]!.get!
    let nvotes := ndata.voters.length
    let oval := codec.dec data
    let pcert := match oval with
      | some (.rawVote pcert) => pcert
      | _ => none
    let rec_ : HSViewChangeVoteImplementation.Record :=
      { raw := data, pcert := pcert, sig := sigs[0]! }
    let nvoters := ndata.voters ++ [(src, rec_)]
    let idx := HSViewChangeVoteImplementation.greatestCertificateIndex
        priv.nodes.length nvoters

    let ok2 := if pcert.isSome then ccheck pcert.get! () else none
    let vval : ViewValue :=
        if ok2.isSome then ok2.get! else none
    let votes1 := ndata.votes.insert src (rec_, vval)

    if src ∉ ndata.votes ∧ idx < nvoters.length ∧ nvoters[idx]!.1 ∈ votes1 ∧
        Quorum.supermajority priv.nodes.length (nvotes + 1) then
      some (votes1.get! nvoters[idx]!.1).2
    else
      none
  else
    none

noncomputable def voteNewCertificate
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) (pcertx :
        (ValueCertificate → RuntimeLibrary.FutureOption ViewValue))
    (priv : Private) (id : NodeID) (src : NodeID)
    (data : Runtime.Message) (sigs : List Signature) : Option ViewValue :=
  voteNewCertificateHelper codec pcertx priv id src data sigs

noncomputable def AddPrepareCertificate {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : HSViewChangeVoteAPI.CheckViewProofQ) : Prop :=
  let honest := EnumeratedNetwork.honestNodes priv.nodes
  let verify := EnumeratedNetwork.verify crypto honest priv.signed
  id < priv.nodes.length ∧
  priv.nodes[id]!.isSome ∧
  (let node := priv.nodes[id]!.get!
   (codec.dec msg).isSome ∧
   (match codec.dec msg with
    | some (.vote vsrc vraw vproof) =>
      vsrc ∉ node.votes ∧
      vsrc < node.params.size ∧
      sigs.length = 1 ∧
      (codec.dec vraw).isSome ∧
      (match codec.dec vraw with
       | some (.rawVote pcert) =>
         verify vsrc vraw sigs[0]! () ∧
         (pcert.isSome → (ccheck pcert.get! ()).isSome) ∧
         (node.vproof.isNone → pfcheck vproof ())
       | _ => False)
    | _ => False))

noncomputable def validator {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) :
    AbstractHSViewChangeVote.PrivateCall Private :=
  { Authentic := CheckAuthentic codec,
    vote := decodeVoteAnyway crypto codec,
    entry := fun raw => match codec.dec raw with
      | some (.entry proof) => some proof
      | _ => none,
    voteNewCertificate := HSViewChangeRemoveNetwork.voteNewCertificate codec,
    vcertx := extractPrepareCertificate crypto codec,
    Pcert' := AddPrepareCertificate crypto codec }

abbrev Route (Nonce : Type) :=
  AbstractHSViewChangeVote.Route Private HSViewChangeVoteAPI.Parameters
    (HSViewChangeVoteImplementation.Node LazySignature)
      HSViewChangeVoteImplementation.Message
    Nonce (Nat × Nat)

def interpretParams (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature))) :
    AbstractHSViewChangeVote.Parameters :=
  let honest := AbstractHSViewChangeVote.seqHonest nodes
  let id := SeqUtil.find honest

  if id < nodes.length ∧ nodes[id]!.isSome then
    let node := nodes[id]!.get!
    { duration0 := node.params.duration0, view := node.params.view }
  else
    { duration0 := 0, view := 0 }

noncomputable def pendingVotesBetween
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (dest : NodeID)
    (src : NodeID) : Finset EnumeratedNetwork.MessageEvent :=
  pendingm.filter (fun evt =>
    evt.src = src ∧ evt.dest = dest ∧ (codec.dec evt.msg).isSome ∧
    (match codec.dec evt.msg with | some (.vote _ _ _) => True | _ => False))

def messageEventCreatedSet (evts : Finset EnumeratedNetwork.MessageEvent) : Finset Time :=
  evts.image (fun evt => evt.created)

noncomputable def firstPendingVoteBetween
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (dest : NodeID) (src : NodeID) : Option EnumeratedNetwork.MessageEvent :=
  let pending := pendingVotesBetween codec pendingm dest src
  if src < nodes.length ∧ nodes[src]!.isSome ∧ nodes[src]!.get!.send.isSome ∧
      nodes[src]!.get!.vproof.isSome ∧ pending.card > 0 then
    let created := Set_.min_ (messageEventCreatedSet pending)

    let data := codec.enc (rawVote nodes[src]!.get!.send.get!)

    let vote0 := codec.enc (HSViewChangeVoteImplementation.Message.vote src data
      nodes[src]!.get!.vproof.get!.1)
    let evt0 : EnumeratedNetwork.MessageEvent :=
      { created := created, dest := dest, src := src, msg := vote0,
          sigs := [data] }
    if evt0 ∈ pending then
      some evt0
    else
      none
  else
    none

noncomputable def honestCreatedBetween
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (delay : Time) (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (dest : NodeID) (src : NodeID) : Time :=
  let evt := firstPendingVoteBetween codec pendingm nodes dest src
  if dest < nodes.length ∧ nodes[dest]!.isSome ∧
    src ∈ nodes[dest]!.get!.votes then
    0
  else if evt.isSome then
    evt.get!.created
  else
    0

noncomputable def honestDeadlineSet
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (delay : Time) (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature))) :
    Finset Time :=
  ((Finset.range nodes.length ×ˢ Finset.range nodes.length).filter (fun p =>
      p.1 < nodes.length ∧ p.2 < nodes.length ∧ nodes[p.1]!.isSome ∧
          nodes[p.2]!.isSome)).image
    (fun p => honestCreatedBetween codec delay pendingm nodes p.2 p.1)

theorem in_honestDeadlineSet
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (delay : Time) (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (mtime : Time) (h : mtime ∈ honestDeadlineSet codec delay pendingm nodes) :
    ∃ src dest : NodeID, src < nodes.length ∧ dest < nodes.length ∧
      nodes[src]!.isSome ∧ nodes[dest]!.isSome ∧
      honestCreatedBetween codec delay pendingm nodes dest src = mtime := by
  simp only [honestDeadlineSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range] at h
  obtain ⟨⟨src, dest⟩, ⟨-, hs, hd, hns, hnd⟩, he⟩ := h
  exact ⟨src, dest, hs, hd, hns, hnd, he⟩

noncomputable def sourceDeadlines
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (delay : Time) (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (dest : NodeID) : List (Option Time) :=
  Dafny.Seq.gen nodes.length (fun src : Fin nodes.length =>
    if nodes[src].isSome ∧ dest < nodes.length ∧ nodes[dest]!.isSome ∧
        src.val ∈ nodes[dest]!.get!.votes then
      some 0
    else if nodes[src].isSome ∧
        (firstPendingVoteBetween codec pendingm nodes dest src).isSome then
      some (firstPendingVoteBetween codec pendingm nodes dest src).get!.created
    else
      none)

def boundedTime (times : List (Option Time)) (bound : Time) : Partition.T :=
  Dafny.Seq.gen times.length (fun i : Fin times.length =>
    times[i].isSome && decide (times[i].get! ≤ bound))

def majorityTimeBounds (honest : Nat) (times : List (Option Time)) :
    Partition.T :=
  Dafny.Seq.gen times.length (fun i : Fin times.length =>
    times[i].isSome &&
    Quorum.majority honest (Partition.count (boundedTime times times[i].get!)))

def majorityTimeBoundSet (honest : Nat) (times : List (Option Time)) :
    Finset Time :=
  let bounds := majorityTimeBounds honest times
  ((Finset.range bounds.length).filter (fun id =>
      id < bounds.length ∧ bounds[id]! = true ∧ times[id]!.isSome)).image
    (fun id => times[id]!.get!)

noncomputable def leastMajorityBound (honest : Nat)
    (times : List (Option Time)) : Time :=
  Set_.min_ (majorityTimeBoundSet honest times)

noncomputable def honestMajorityDeadlineSet
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (delay : Time) (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature))) :
    Finset Time :=
  ((Finset.range nodes.length).filter
    (fun dest => dest < nodes.length ∧ nodes[dest]!.isSome)).image (fun dest =>
      leastMajorityBound
        (Partition.count (AbstractHSViewChangeVote.seqHonest nodes))
        (sourceDeadlines codec delay pendingm nodes dest))

theorem in_honestMajorityDeadlineSet
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (delay : Time) (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (mtime : Time)
    (h : mtime ∈ honestMajorityDeadlineSet codec delay pendingm nodes) :
    ∃ dest : NodeID, dest < nodes.length ∧ nodes[dest]!.isSome ∧
      leastMajorityBound
        (Partition.count (AbstractHSViewChangeVote.seqHonest nodes))
        (sourceDeadlines codec delay pendingm nodes dest) = mtime := by
  simp only [honestMajorityDeadlineSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at h
  obtain ⟨dest, ⟨-, hd, hnd⟩, he⟩ := h
  exact ⟨dest, hd, hnd, he⟩

def TransmissionLive (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (nodes : List (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (src : NodeID)
    (dest : NodeID) : Prop :=
  src < nodes.length ∧
  nodes[src]!.isSome ∧
  dest < nodes.length ∧
  nodes[dest]!.isSome ∧

  nodes[src]!.get!.send.isSome ∧
  nodes[src]!.get!.vproof.isSome
  →
  (pendingVotesBetween codec pendingm dest src).card > 0 ∨
  (src ∈ nodes[dest]!.get!.votes)

def ProtocolStable (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (nodes : List (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (pendingm : Finset EnumeratedNetwork.MessageEvent) : Prop :=
  ∀ src dest, TransmissionLive codec nodes pendingm src dest

def interpretNode (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (params : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (id : NodeID)
    (node : HSViewChangeVoteImplementation.Node LazySignature) :
    AbstractHSViewChangeVote.Node :=
  let time := if id ∈ st.sched.donet then st.sched.donet.get! id else 0
  { vproof := node.vproof,
    send := node.send,
    recv := node.cert.isSome,
    start := node.start,
    time := time }

noncomputable def computeDeadline
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (params : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) : Option Time :=
  let pstable := ProtocolStable codec st.nodes st.sched.pendingm
  let nodes := ProofBuilder.interpretNodes interpretNode codec params st
  if AbstractHSViewChangeVote.AllDelivered nodes then
    none
  else if pstable ∧
      (AbstractHSViewChangeVote.seqHonest nodes =
          AbstractHSViewChangeVote.nodesSent nodes) then
    let hset :=
        honestDeadlineSet codec st.sched.delay st.sched.pendingm st.nodes
    some (Set_.max_ hset + st.sched.delay + 1)
  else if pstable ∧ AbstractHSViewChangeVote.MajoritySent nodes then
    let hset := honestMajorityDeadlineSet codec st.sched.delay
        st.sched.pendingm st.nodes
    some (Set_.max_ hset + st.sched.delay + st.sched.delay + 2)
  else
    none

noncomputable def interpretDeadline
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (params : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) : Option Time :=
  let otime := computeDeadline codec params st
  if otime.isSome ∧ otime.get! ≤ st.sched.time then
    some st.sched.time
  else
    otime

noncomputable def interpretPrepareCertificates (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature))) : Finset
      (ValueCertificate × ViewValue) :=
  ((Finset.range nodes.length).filter
    (fun id => id < nodes.length ∧ nodes[id]!.isSome)).biUnion (fun id =>
      (nodes[id]!.get!.votes.keys.filter (fun src =>
          src ∈ nodes[id]!.get!.votes ∧
          (nodes[id]!.get!.votes.get! src).1.pcert.isSome)).image
        (fun src =>
          let vote := nodes[id]!.get!.votes.get! src
          (vote.1.pcert.get!, vote.2)))

noncomputable def pendingEntries
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (d : NodeID) :
    Finset EnumeratedNetwork.MessageEvent :=
  st.sched.pendingm.filter (fun e =>
    e.dest = d ∧ e.src < st.nodes.length ∧ st.nodes[e.src]!.isSome = true ∧
      ∃ p, e.msg = codec.enc (HSViewChangeVoteImplementation.Message.entry p))

noncomputable def earliestEntry (pending : Finset EnumeratedNetwork.MessageEvent)
    (delay : Time) : Option Time :=
  if h : pending.Nonempty then
    some ((pending.image (·.created)).min' (h.image _) + delay)
  else
    none

noncomputable def interpretEntryreach
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (d : NodeID) : Option Time :=
  if d < st.nodes.length ∧ st.nodes[d]!.isSome = true then
    earliestEntry (pendingEntries codec st d) st.sched.delay
  else
    none

noncomputable def firstPendingEntry
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (d : NodeID) :
    Option EnumeratedNetwork.MessageEvent :=
  if h : (pendingEntries codec st d).Nonempty then some h.choose else none

noncomputable def entryCount
    (nodes : List (Option (HSViewChangeVoteImplementation.Node LazySignature))) :
    Nat :=
  ((Finset.range nodes.length).filter (fun i =>
    ¬ (nodes[i]!.isSome = true ∧ nodes[i]!.get!.vproof.isSome = true))).card

noncomputable def relayMeasure
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (d : NodeID) :
    (Nat × Nat) × HSViewChangeNetwork.Task :=
  if d < st.nodes.length ∧ st.nodes[d]!.isSome = true ∧
      st.nodes[d]!.get!.vproof.isNone = true ∧
      (firstPendingEntry codec st d).isSome = true then
    ((1, entryCount st.nodes),
      EnumeratedNetwork.Task.messageF (firstPendingEntry codec st d).get!)
  else
    ((0, 0), EnumeratedNetwork.Task.tickF)

noncomputable def interpretExtra
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (params : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) :
    AbstractHSViewChangeVote.ExtraState Private :=
  { params := interpretParams st.nodes,
    priv := interpretPrivate st.nodes st.sched.signed,
    pcerts := interpretPrepareCertificates st.nodes,
    pstable := decide (ProtocolStable codec st.nodes st.sched.pendingm),
    deadline := interpretDeadline codec params st,
    entryreach := interpretEntryreach codec st }

noncomputable def nextPrivate {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    Private :=
  let st' :=
    EnumeratedNetwork.nextState crypto addr (HSViewChangeVoteImplementation.program.handle codec)
    st tr
  interpretPrivate st'.nodes st'.sched.signed

def NextNewSuperminority {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) : Prop :=
  match tr with
  | .local_ dest _ (.message _ _ msg _) =>
    dest < st.nodes.length ∧
    st.nodes[dest]!.isSome ∧
    (let node := st.nodes[dest]!.get!
     (codec.dec msg).isSome ∧
     (match codec.dec msg with
      | some (.vote src _ _) =>
        src ∉ node.votes ∧
        node.send.isNone ∧
        Quorum.superminority node.params.size (node.voters.length + 1)
      | _ => False))
  | _ => False

noncomputable def nextDeadline {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (params : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    Option Time :=
  let st' :=
    EnumeratedNetwork.nextState crypto addr (HSViewChangeVoteImplementation.program.handle codec)
    st tr
  interpretDeadline codec params st'

theorem interpretDeadline_not_past
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (params : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) :
    let d := interpretDeadline codec params st
    d.isSome → st.sched.time ≤ d.get! := by
  simp only [interpretDeadline]
  split_ifs with h
  · simp
  · intro hs
    unfold Time at *
    simp only [not_and, not_le] at h
    exact Nat.le_of_lt (h hs)

noncomputable def NextProtocolStable {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) : Prop :=
  let st' :=
    EnumeratedNetwork.nextState crypto addr (HSViewChangeVoteImplementation.program.handle codec)
    st tr
  ProtocolStable codec st'.nodes st'.sched.pendingm

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    AbstractHSViewChangeVote.ExtraTransition Private :=
  { priv := nextPrivate crypto addr codec st tr,
    nsuperminority := decide (NextNewSuperminority crypto codec st tr),
    pstable := decide (NextProtocolStable crypto addr codec st tr),
    deadline := nextDeadline crypto addr codec cparams st tr,
    entryreach := interpretEntryreach codec
      (EnumeratedNetwork.nextState crypto addr
        (HSViewChangeVoteImplementation.program.handle codec) st tr) }

def nodesStarted (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature))) :
    Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.vproof.isSome)

theorem nodesStarted_spec (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature))) :
    nodes.length = (nodesStarted nodes).length := by
  simp [nodesStarted]

def receiveBase (nsc : Nat) (hsize : Nat) (left : Nat) : Nat :=
  (nsc * (hsize + 1) + left) * 4 + 4

theorem receiveBase_spec (nsc : Nat) (hsize : Nat) (left : Nat) :
    receiveBase nsc hsize left ≥ 4 := by
  unfold receiveBase; omega

theorem receiveBase_less (nsc : Nat) (nsc' : Nat) (hsize : Nat)
    (left : Nat) (left' : Nat) (h1 : left ≤ hsize) (h2 : left' ≤ hsize)
    (h3 : nsc' < nsc ∨ (nsc' = nsc ∧ left' < left)) :
    receiveBase nsc' hsize left' + 3 < receiveBase nsc hsize left := by
  have _hb := h1
  unfold receiveBase
  rcases h3 with h | ⟨rfl, h⟩
  · have : nsc' * (hsize + 1) + (hsize + 1) ≤ nsc * (hsize + 1) := by
      have := Nat.mul_le_mul_right (hsize + 1) (Nat.succ_le_of_lt h)
      simpa [Nat.succ_mul] using this
    omega
  · omega

noncomputable def receiveMeasureAt
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (duration : Nat) (base : Nat)
    (dest : NodeID) (src : NodeID) : (Nat × Nat) × HSViewChangeNetwork.Task :=
  let evt := firstPendingVoteBetween codec st.sched.pendingm st.nodes dest src
  if evt.isSome then
    ((base, 0), EnumeratedNetwork.Task.messageF evt.get!)
  else if src < st.nodes.length ∧ st.nodes[src]!.isSome then
    let snode := st.nodes[src]!.get!
    let sdeadline := snode.sent + duration
    if st.sched.time ≤ sdeadline then
      let left := sdeadline - st.sched.time
      ((base + 3, left), EnumeratedNetwork.Task.tickF)
    else if src ∉ st.sched.donet then
      ((base + 2, 0), EnumeratedNetwork.Task.timeoutF src)
    else
      let left :=
          if snode.time ≤ sdeadline + 1 then sdeadline + 1 - snode.time else 0
      ((base + 1, left), EnumeratedNetwork.Task.timeoutF src)
  else
    ((0, 0), EnumeratedNetwork.Task.tickF)

theorem receiveMeasureAt_spec
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (duration : Nat) (base : Nat)
    (dest : NodeID) (src : NodeID) :
    let res := receiveMeasureAt codec st duration base dest src
    res.1.1 = 0 ∨ (base ≤ res.1.1 ∧ res.1.1 ≤ base + 3) := by
  simp only [receiveMeasureAt]
  split_ifs <;> simp

noncomputable def receiveTarget
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (params : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State) :
    NodeID × NodeID × Nat :=
  let ast := ProofBuilder.interpretStateExtra codec params interpretExtra
    interpretNode st
  let hpart := AbstractHSViewChangeVote.seqHonest ast.nodes
  let hsize := Partition.count hpart
  let spart := AbstractHSViewChangeVote.nodesSent ast.nodes
  let nspart := Partition.compl_ spart hpart
  let adest := match atask with
    | .sendF dest => dest
    | .receiveF dest => dest
    | .relayF dest => dest
  let dest := if spart ≠ hpart then SeqUtil.find nspart else adest

  if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
    let dnode := st.nodes[dest]!.get!
    let vpart := voterPartition st.nodes.length dnode.voters
    let hvpart := Partition.and_ hpart vpart
    let hvsize := Partition.count hvpart
    let left := if hvsize ≤ hsize then hsize - hvsize else 0
    let nhvpart := Partition.compl_ hvpart spart
    let src := SeqUtil.find nhvpart
    (dest, src, receiveBase (Partition.count nspart) hsize left)
  else
    (dest, 0, 0)

noncomputable def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (params : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State) :
    (Nat × Nat) × HSViewChangeNetwork.Task :=
  let ast := ProofBuilder.interpretStateExtra codec params interpretExtra
    interpretNode st

  let hpart := AbstractHSViewChangeVote.seqHonest ast.nodes
  let _hsize := Partition.count hpart
  let adest := match atask with
    | .sendF dest => dest
    | .receiveF dest => dest
    | .relayF dest => dest
  if adest < st.nodes.length ∧ st.nodes[adest]!.isSome then
    let node := st.nodes[adest]!.get!
    let duration :=
      ProtocolDefinitions.duration node.params.duration0 node.params.size
      node.params.view

    match atask with
    | .sendF _ =>
      if node.vproof.isNone then
        let started := nodesStarted st.nodes
        let src := SeqUtil.find started

        if src < st.nodes.length ∧ st.nodes[src]!.isSome then
          let snode := st.nodes[src]!.get!
          let evt :=
              firstPendingVoteBetween codec st.sched.pendingm st.nodes adest src
          if evt.isSome then
            ((3 + src + src + src + src, 0), EnumeratedNetwork.Task.messageF evt.get!)
          else
            let sdeadline := snode.sent + duration
            if st.sched.time ≤ sdeadline then
              let left := sdeadline - st.sched.time
              ((3 + src + src + src + src + 3, left), EnumeratedNetwork.Task.tickF)
            else if src ∉ st.sched.donet then
              ((3 + src + src + src + src + 2, 0), EnumeratedNetwork.Task.timeoutF src)
            else
              let left :=
                  if snode.time ≤ sdeadline +
                  1 then sdeadline + 1 - snode.time else 0
              ((3 + src + src + src + src + 1, left), EnumeratedNetwork.Task.timeoutF src)
        else
          ((0, 0), EnumeratedNetwork.Task.tickF)
      else
        let deadline := node.sent + duration
        if st.sched.time ≤ deadline then
          let left := deadline - st.sched.time
          ((2, left), EnumeratedNetwork.Task.tickF)
        else if adest ∉ st.sched.donet then
          ((1, 0), EnumeratedNetwork.Task.timeoutF adest)
        else
          let left :=
              if node.time ≤ deadline + 1 then deadline + 1 - node.time else 0
          ((0, left), EnumeratedNetwork.Task.timeoutF adest)

    | .receiveF _ =>
      let target := receiveTarget codec params atask st
      let dest := target.1
      let src := target.2.1
      let base := target.2.2
      if base = 0 then
        ((0, 0), EnumeratedNetwork.Task.tickF)
      else
        receiveMeasureAt codec st duration base dest src

    | .relayF _ => relayMeasure codec st adest

  else
    ((0, 0), EnumeratedNetwork.Task.tickF)

end HSViewChangeRemoveNetwork
