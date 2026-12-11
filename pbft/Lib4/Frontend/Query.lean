import Lib4.Frontend.HandleValid
import Framework.Pbftaux.Spec.SpecLibrary

open Runtime (NodeID Time Event Signature)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace FrontendRemoveNetwork

theorem cv_decode_encode (cv : ClientValueCodec.ClientValue) :
    ClientValueCodec.decode (ClientValueCodec.encode cv) = cv := by
  simp [ClientValueCodec.decode, ClientValueCodec.encode]

theorem signed_raw {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (src : NodeID) (raw : Runtime.Message) (sig : Signature)
    (cnt : FrontendAPI.Counter) (pay : Runtime.Message)
    (hs : src < st.nodes.length ∧ st.nodes[src]!.isSome = true)
    (hv : verifier crypto (Private.mk st.nodes st.sched.signed) src
        raw sig () = true) (hr : codec.dec raw = some (.rawRequest cnt pay)) :
    cnt ∈ st.nodes[src]!.get!.issued ∧ cnt < st.nodes[src]!.get!.submitted ∧
      pay = issuedAt st.nodes[src]!.get!.issued cnt := by
  have he := verifier_signed crypto st src raw sig hs hv
  rcases h2.2.2.1 (EnumeratedNetwork.Envelope.mk src raw)
    ⟨he, hs.1, hs.2⟩ with ⟨c, hc1, hc2, hc3⟩ | ⟨i, c, ep, r, hc3⟩
  swap
  · simp only at hc3
    rw [hc3, decodes codec _ h1] at hr
    cases hr
  simp only at hc3
  rw [hc3, reqRaw, reqRawP, decodes codec _ h1] at hr
  simp only [Option.some.injEq,
      FrontendAPI.Message.rawRequest.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨hc1, hc2, rfl⟩

theorem interp_issued_at (n : FrontendImplementation.Node) (cnt : Nat)
    (h : cnt < n.nextCounter) :
    (interpretNodeHelper n).issued[cnt]! = issuedAt n.issued cnt := by
  simp only [interpretNodeHelper, interpretIssued, interpretIssuedOf]
  rw [getElem!_pos _ cnt (by simpa using h)]
  simp [Dafny.Seq.getElem_gen]

theorem request_authentic {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st)
    (src : NodeID) (raw : Runtime.Message) (sig : Signature)
    (cnt : FrontendAPI.Counter) (pay : Runtime.Message)
    (hv : verifier crypto (Private.mk st.nodes st.sched.signed) src
        raw sig () = true) (hr : codec.dec raw = some (.rawRequest cnt pay))
    (node : AbstractFrontend.Node)
    (hn : HonestNode (aState codec cparams st).nodes src node) :
    cnt < node.issued.length ∧ cnt < node.submitted ∧
      pay = node.issued[cnt]! := by
  obtain ⟨hi, hsome, rfl⟩ := honestNode_iff_get!.1 hn
  have hA := a_nodeAt codec cparams st src
  rw [hA.1] at hi
  have hs : src < st.nodes.length ∧ st.nodes[src]!.isSome = true :=
    ⟨hi, by rw [← hA.2.1 hi]; exact hsome⟩
  obtain ⟨c1, c2, c3⟩ :=
    signed_raw crypto (addr := addr) codec cparams st h1 h2 src raw sig cnt pay hs hv hr
  rw [hA.2.2 hs]
  have hlt : cnt < st.nodes[src]!.get!.nextCounter :=
    ((h2.1 src hs).2.2.2.2.1 cnt).1 c1
  refine ⟨by rw [show (interpretNodeHelper _).issued.length = _ from
    issued_length _]; exact hlt, c2, ?_⟩
  rw [interp_issued_at _ _ hlt]
  exact c3

theorem isBatch_packPair (m : Runtime.Message) (sig : Signature) :
    ClientValueCodec.isBatch (RuntimeLibrary.packPair m sig) = false := by
  unfold RuntimeLibrary.packPair
  rw [ByteArray.append_assoc]
  exact ClientValueCodec.isBatch_encodeNat_append _ _

theorem unseal_shape {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message) (priv : Private)
    (proof : ViewProof) (v : ProtocolDefinitions.Value)
    (hv : unseal_ crypto codec priv proof = some v) :
    ClientValueCodec.isBatch proof = false ∧
    ∃ m sig src raw cnt pay, RuntimeLibrary.unpackPair proof = some (m, sig) ∧
      codec.dec m = some (.request src raw) ∧
      codec.dec raw = some (.rawRequest cnt pay) ∧ src < priv.nodes.length ∧
      verifier crypto priv src raw sig () = true ∧
      v = ClientValueCodec.encode { src := src, cnt := cnt, pay := pay } := by
  unfold unseal_ at hv
  by_cases hb : ClientValueCodec.isBatch proof = true
  · simp [hb] at hv
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv
  refine ⟨by simpa using hb, ?_⟩
  rcases hp : RuntimeLibrary.unpackPair proof with _ | ⟨m, sig⟩ <;> rw [hp] at hv
  · simp at hv
  dsimp only at hv
  split at hv
  case h_2 => simp at hv
  rename_i src raw hm
  split at hv
  case h_2 => simp at hv
  rename_i cnt pay hr
  split_ifs at hv with hsz hver
  simp only [Option.some.injEq] at hv
  exact ⟨m, sig, src, raw, cnt, pay, rfl, hm, hr, Nat.lt_of_not_le hsz, hver,
    hv.symm⟩

theorem unsealAuthentic_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) :
    AbstractFrontend.UnsealAuthentic (privateCall crypto codec)
      (aState codec cparams st) := by
  intro proof v hv
  obtain ⟨hb, m, sig, src, raw, cnt, pay, -, -, hr, -, hver, rfl⟩ :=
    unseal_shape crypto codec _ proof v hv
  refine ⟨⟨hb, ClientValueCodec.isBatch_encode _⟩, by rw [cv_decode_encode], ?_⟩
  intro cv node hn
  simp only [cv, cv_decode_encode] at hn ⊢
  exact request_authentic crypto (addr := addr) codec cparams st h1 h2 src raw sig cnt pay
    hver hr node hn

theorem validate_shape {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (r : Key × ProtocolDefinitions.Value × ViewProof)
    (h : validateRequest crypto codec priv id msg sigs = some r) :
    ∃ sig src raw cnt pay, sigs = [sig] ∧ codec.dec msg = some (.request src raw) ∧
      codec.dec raw = some (.rawRequest cnt pay) ∧ src < priv.nodes.length ∧
      verifier crypto priv src raw sig () = true ∧
      r = ((src, cnt), ClientValueCodec.encode
        { src := src, cnt := cnt, pay := pay },
        RuntimeLibrary.packPair msg sig) := by
  unfold validateRequest at h
  rcases sigs with _ | ⟨sig, _ | ⟨s2, rest⟩⟩
  · simp at h
  swap
  · simp at h
  dsimp only at h
  split at h
  case h_2 => simp at h
  rename_i src raw hm
  split at h
  case h_2 => simp at h
  rename_i cnt pay hr
  split_ifs at h with hsz hver
  simp only [Option.some.injEq] at h
  exact ⟨sig, src, raw, cnt, pay, rfl, hm, hr, Nat.lt_of_not_le hsz, hver, h.symm⟩

theorem requestKeyed_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) :
    AbstractFrontend.RequestKeyed (privateCall crypto codec)
      (aState codec cparams st) := by
  intro id msg sigs hs
  have hR : (privateCall crypto codec).request (aState codec cparams st).extra.priv
      id msg sigs = validateRequest crypto codec
        (Private.mk st.nodes st.sched.signed) id msg sigs := rfl
  rw [hR] at hs ⊢
  obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨sig, src, raw, cnt, pay, rfl, hm, hr, hsz, hver, rfl⟩ :=
    validate_shape crypto codec _ id msg sigs r0 hr0
  simp only [hr0, Option.get!_some]
  refine ⟨by simp [cv_decode_encode, ClientValueCodec.keyOf], ?_, ?_⟩
  · intro node hn
    exact (request_authentic crypto (addr := addr) codec cparams st h1 h2 src raw sig cnt pay
      hver hr node hn).2.1
  · show unseal_ crypto codec _ _ = _
    have hnb := isBatch_packPair msg sig
    simp [unseal_, hnb, SpecLibrary.unpack_pack, hm, hr]
    exact ⟨hsz, hver⟩

theorem ingress_shape (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node) (input : NodeRuntime.QueryInput LazySignature)
    (msg : Runtime.Message) (sigs : List Signature)
    (he : input.evt = .message msg sigs) (c : FrontendAPI.Ingress)
    (h : FrontendImplementation.ingress codec node input () = some c) :
    ∃ sig src raw cnt pay, sigs = [sig] ∧ codec.dec msg = some (.request src raw) ∧
      codec.dec raw = some (.rawRequest cnt pay) ∧ src < node.params.size ∧
      c = { key := (src, cnt),
            val := ClientValueCodec.encode { src := src, cnt := cnt, pay := pay },
            proof := RuntimeLibrary.packPair msg sig,
            ok := input.sys.verify src raw sig } := by
  unfold FrontendImplementation.ingress at h
  rw [he] at h
  rcases sigs with _ | ⟨sig, _ | ⟨s2, rest⟩⟩
  · simp at h
  swap
  · simp at h
  simp only [List.length_singleton, ↓reduceDIte] at h
  split at h
  case h_2 => simp at h
  rename_i src raw hm
  split at h
  case h_2 => simp at h
  rename_i cnt pay hr
  split_ifs at h with hsz
  simp only [Option.some.injEq] at h
  exact ⟨sig, src, raw, cnt, pay, rfl, hm, hr, Nat.lt_of_not_le hsz, by
    rw [← h]; rfl⟩

theorem ingress_of (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node) (input : NodeRuntime.QueryInput LazySignature)
    (msg : Runtime.Message) (sig : Signature) (src : NodeID)
    (raw : Runtime.Message) (cnt : FrontendAPI.Counter) (pay : Runtime.Message)
    (he : input.evt = .message msg [sig])
    (hm : codec.dec msg = some (.request src raw))
    (hr : codec.dec raw = some (.rawRequest cnt pay))
    (hsz : src < node.params.size) :
    FrontendImplementation.ingress codec node input () =
      some { key := (src, cnt),
             val := ClientValueCodec.encode { src := src, cnt := cnt, pay := pay },
             proof := RuntimeLibrary.packPair msg sig,
             ok := input.sys.verify src raw sig } := by
  unfold FrontendImplementation.ingress
  rw [he]
  simp only [List.length_singleton, ↓reduceDIte, hm, hr, Nat.not_le.2 hsz,
    ↓reduceIte]
  rfl

theorem ingress_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (id : NodeID) (evt : Event)
    (node : FrontendImplementation.Node) (input : NodeRuntime.QueryInput LazySignature)
    (h2 : node.params.size = st.nodes.length)
    (h4 : ∀ a b c, input.sys.verify a b c () =
      verifier crypto (Private.mk st.nodes st.sched.signed) a b c ())
    (h5 : input.evt = evt) :
    AbstractFrontend.IngressValid codec (privateCall crypto codec)
      (aState codec cparams st) id evt
      (FrontendImplementation.interfaceHelper codec node input) := by
  have hR : ∀ msg sigs, (privateCall crypto codec).request
      (aState codec cparams st).extra.priv id msg sigs = validateRequest crypto codec
        (Private.mk st.nodes st.sched.signed) id msg sigs := fun _ _ => rfl
  cases evt with
  | message msg sigs =>
    refine ⟨fun c hc => ?_, fun c hc hok => ?_, fun k v p hv => ?_⟩
    · obtain ⟨_, _, _, _, _, _, hm, _⟩ := ingress_shape codec node input msg sigs h5 c hc
      rw [hm]; rfl
    · obtain ⟨sig, src, raw, cnt, pay, rfl, hm, hr, hsz, rfl⟩ :=
        ingress_shape codec node input msg sigs h5 c hc
      rw [hR]
      have hver : verifier crypto (Private.mk st.nodes st.sched.signed) src raw sig ()
          = true := by rw [← h4]; exact hok
      rw [h2] at hsz
      simp [validateRequest, hm, hr, Nat.not_le.2 hsz, hver]
    · rw [hR] at hv
      obtain ⟨sig, src, raw, cnt, pay, rfl, hm, hr, hsz, hver, hkv⟩ :=
        validate_shape crypto codec _ id msg sigs (k, v, p) hv
      simp only [Prod.mk.injEq] at hkv
      obtain ⟨rfl, rfl, rfl⟩ := hkv
      refine ⟨_, ingress_of codec node input msg sig src raw cnt pay h5 hm hr
        (by rw [h2]; exact hsz), rfl, rfl, rfl, ?_⟩
      show input.sys.verify src raw sig () = true
      rw [h4]; exact hver
  | _ =>
    show FrontendImplementation.ingress codec node input () = none
    unfold FrontendImplementation.ingress
    rw [h5]

theorem readRequest_shape (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node) (input : NodeRuntime.QueryInput LazySignature)
    (p : ViewProof) (c : FrontendAPI.Ingress)
    (h : FrontendImplementation.readRequest codec node input p = some c) :
    ClientValueCodec.isBatch p = false ∧
    ∃ m sig src raw cnt pay, RuntimeLibrary.unpackPair p = some (m, sig) ∧
      codec.dec m = some (.request src raw) ∧
      codec.dec raw = some (.rawRequest cnt pay) ∧ src < node.params.size ∧
      c = { key := (src, cnt),
            val := ClientValueCodec.encode { src := src, cnt := cnt, pay := pay },
            proof := p,
            ok := input.sys.verify src raw sig } := by
  unfold FrontendImplementation.readRequest at h
  by_cases hb : ClientValueCodec.isBatch p = true
  · simp [hb] at h
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨by simpa using hb, ?_⟩
  rcases hp : RuntimeLibrary.unpackPair p with _ | ⟨m, sig⟩ <;> rw [hp] at h
  · simp at h
  dsimp only at h
  split at h
  case h_2 => simp at h
  rename_i src raw hm
  split at h
  case h_2 => simp at h
  rename_i cnt pay hr
  split_ifs at h with hsz
  simp only [Option.some.injEq] at h
  exact ⟨m, sig, src, raw, cnt, pay, rfl, hm, hr, Nat.lt_of_not_le hsz, h.symm⟩

theorem readValid_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State)
    (node : FrontendImplementation.Node) (input : NodeRuntime.QueryInput LazySignature)
    (h2 : node.params.size = st.nodes.length)
    (h4 : ∀ a b c, input.sys.verify a b c () =
      verifier crypto (Private.mk st.nodes st.sched.signed) a b c ()) :
    AbstractFrontend.ReadValid (privateCall crypto codec)
      (aState codec cparams st)
      (FrontendImplementation.interfaceHelper codec node input) := by
  have hU : ∀ p, (privateCall crypto codec).unseal_
      (aState codec cparams st).extra.priv p = unseal_ crypto codec
        (Private.mk st.nodes st.sched.signed) p := fun _ => rfl
  refine ⟨fun p c hc => ?_, fun p v hv => ?_⟩
  · obtain ⟨hb, m, sig, src, raw, cnt, pay, hp, hm, hr, hsz, rfl⟩ :=
      readRequest_shape codec node input p c hc
    refine ⟨rfl, by simp [cv_decode_encode, ClientValueCodec.keyOf], ?_⟩
    rw [hU]
    show input.sys.verify src raw sig () = true ↔ _
    rw [h4, h2] at *
    simp [unseal_, hb, hp, hm, hr, Nat.not_le.2 (h2 ▸ hsz)]
  · rw [hU] at hv
    obtain ⟨hb, m, sig, src, raw, cnt, pay, hp, hm, hr, hsz, -, rfl⟩ :=
      unseal_shape crypto codec _ p v hv
    refine ⟨{ key := (src, cnt),
              val := ClientValueCodec.encode { src := src, cnt := cnt, pay := pay },
              proof := p, ok := input.sys.verify src raw sig }, ?_, rfl⟩
    show FrontendImplementation.readRequest codec node input p = _
    unfold FrontendImplementation.readRequest
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hp, hm, hr]
    rw [ite_eq_right (Nat.not_le.2 (by rw [h2]; exact hsz))]

theorem checkRequest_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State)
    (node : FrontendImplementation.Node) (input : NodeRuntime.QueryInput LazySignature)
    (h2 : node.params.size = st.nodes.length)
    (h4 : ∀ a b c, input.sys.verify a b c () =
      verifier crypto (Private.mk st.nodes st.sched.signed) a b c ())
    (proof : ViewProof) :
    (FrontendImplementation.interfaceHelper codec node input).checkRequest proof () =
      (privateCall crypto codec).unseal_ (aState codec cparams st).extra.priv
        proof := by
  show FrontendImplementation.checkRequest codec node input proof () =
    unseal_ crypto codec (Private.mk st.nodes st.sched.signed) proof
  unfold FrontendImplementation.checkRequest unseal_
  by_cases hb : ClientValueCodec.isBatch proof = true
  · simp [hb, RuntimeLibrary.futureNone]
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  rcases RuntimeLibrary.unpackPair proof with _ | ⟨m, sig⟩
  · rfl
  dsimp only
  rcases codec.dec m with _ | ⟨src, raw⟩ | _ <;> try rfl
  dsimp only
  rcases codec.dec raw with _ | _ | ⟨cnt, pay⟩ <;> try rfl
  dsimp only
  rw [h2]
  split
  · rfl
  · simp only [RuntimeLibrary.FutureOption.get_guard, h4]

theorem queryInput_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (st : FrontendNetwork.State) (id : Nat) (hD : NodesAtDir crypto addr st)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (sign : Runtime.Signer LazySignature) (signed : Finset EnumeratedNetwork.Envelope)
    (evt : Event) : ProgramQuery.Input.atNodes st.nodes[id]!.get!.params.dir
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verifyKey crypto
                     (EnumeratedNetwork.honestNodes st.nodes) signed, hash := crypto.hash },
          evt := evt } =
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.nodeVerify crypto
                   (EnumeratedNetwork.honestNodes st.nodes) signed, hash := crypto.hash },
        evt := evt } := by
  have hdir := hD id _ (honestNode_iff_get!.2 ⟨h1.1, h1.2, rfl⟩)
  have hd : st.nodes[id]!.get!.params.dir.dir = (crypto.directory addr) := hdir.1
  simp only [ProgramQuery.Input.atNodes, ProgramQuery.Cryptography.atNodes]
  rw [EnumeratedNetwork.verifier_verifyKey crypto _ _ _ hd.symm
    (by rw [hdir.2, honestNodes_length])]

theorem queryOk {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (id : NodeID) (evt : Event)
    (input : NodeRuntime.QueryInput LazySignature)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h2 : st.nodes[id]!.get!.params.size = st.nodes.length)
    (h4 : ∀ a b c, input.sys.verify a b c () =
      verifier crypto (Private.mk st.nodes st.sched.signed) a b c ())
    (h5 : input.evt = evt) (h6 : Codec.Invertible codec)
    (h7 : Invar crypto addr codec cparams st) :
    AbstractFrontend.QueryValid codec (privateCall crypto codec)
      (aState codec cparams st) id evt
      (FrontendImplementation.interfaceHelper codec st.nodes[id]!.get!
        input) := by
  have hA := a_nodeAt codec cparams st id
  have hn : HonestNode (aState codec cparams st).nodes id
      (interpretNodeHelper st.nodes[id]!.get!) :=
    honestNode_iff_get!.2 ⟨by rw [hA.1]; exact h1.1,
      by rw [hA.2.1 h1.1]; exact h1.2, hA.2.2 h1⟩
  have hid : st.nodes[id]!.get!.params.id = id := (h7.1 id h1).2.1
  have hRI := h7.2.2.2.2.2 h6
  unfold AbstractFrontend.QueryValid
  rw [ifHonest_of_honestNode hn]
  refine ⟨(issued_length _).symm,
    ingress_ok crypto codec cparams st id evt _ input h2 h4 h5,
    fun p => checkRequest_ok crypto codec cparams st _ input h2 h4 p,
    readValid_ok crypto codec cparams st _ input h2 h4,
    unsealAuthentic_ok crypto (addr := addr) codec cparams st h6 h7,
    requestKeyed_ok crypto (addr := addr) codec cparams st h6 h7, ?_, ?_, ?_⟩
  · show FrontendImplementation.accepted codec st.nodes[id]!.get! input () = _
    unfold FrontendImplementation.accepted
    have hrp : st.nodes[id]!.get!.params.replicas =
        (aState codec cparams st).extra.params.replicas :=
      (h7.1 id h1).2.2.2.2.2.2.2.2.2
    rw [FrontendImplementation.collect_readReplyRel, readingOf_eq, h2, hid,
      ← h5, ← hrp, readReplyEvt_congr codec _ _ _ (fun a b c _ => h4 a b c)]
    rfl
  · intro msg sigs h i c r hx hh
    obtain ⟨n, hhn⟩ := hh
    obtain ⟨hl, hs, -⟩ := honestNode_iff_get!.1 hhn
    have hH : HonestAt st.nodes h :=
      ⟨by rw [← hA.1]; exact hl, by rw [← (a_nodeAt codec cparams st h).2.1
        (by rw [← hA.1]; exact hl)]; exact hs⟩
    exact ⟨hH, readReply_signed crypto codec st h6 h7.2.2.1 msg sigs h i c r hx hH⟩
  · intro c h r hx hh
    obtain ⟨n, hhn⟩ := hh
    obtain ⟨hl, hs, -⟩ := honestNode_iff_get!.1 hhn
    have hH : HonestAt st.nodes h :=
      ⟨by rw [← hA.1]; exact hl, by rw [← (a_nodeAt codec cparams st h).2.1
        (by rw [← hA.1]; exact hl)]; exact hs⟩
    exact ⟨hH, hRI.1 id h1 c h r hx hH⟩

theorem honestNodes_at (nodes : List (Option FrontendImplementation.Node))
    (i : Nat) (h : i < (EnumeratedNetwork.honestNodes nodes).length) :
    (EnumeratedNetwork.honestNodes nodes)[i] = nodes[i]!.isSome := by
  have hi : i < nodes.length := by
    rw [EnumeratedNetwork.honestNodes_spec nodes]; exact h
  simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
  rw [List.getElem!_eq_getElem _ _ hi]

theorem find_ok (nodes : List (Option FrontendImplementation.Node))
    (id0 : Nat) (h1 : id0 < nodes.length ∧ nodes[id0]!.isSome = true) :
    SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length ∧
      nodes[SeqUtil.find (EnumeratedNetwork.honestNodes nodes)]!.isSome = true := by
  have hlen := EnumeratedNetwork.honestNodes_spec nodes
  have hf := SeqUtil.find_spec (EnumeratedNetwork.honestNodes nodes)
  have hlt : SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length := by
    by_contra hc
    have hle : id0 < SeqUtil.find (EnumeratedNetwork.honestNodes nodes) := by omega
    have := SeqUtil.find_at (EnumeratedNetwork.honestNodes nodes) id0 hle
    rw [honestNodes_at] at this
    rw [h1.2] at this; cases this
  have hs1 := hf.2 (by omega)
  rw [honestNodes_at] at hs1
  exact ⟨hlt, hs1⟩

theorem initNodes_get (cparams : List (Option FrontendAPI.Parameters))
    (i : Nat) : (EnumeratedNetwork.initNodes FrontendImplementation.init cparams)[i]! =
      Option.map FrontendImplementation.init cparams[i]! := by
  by_cases hi : i < cparams.length
  · rw [getElem!_pos _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_pos _ i hi]
    simp only [EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_neg _ i hi]
    rfl

theorem init_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State)
    (hAg : ProofBuilder.Params.Agree
      (fun p : FrontendAPI.Parameters => p.toPublicParameters) cparams)
    (hI : FrontendImplementation.implParamsOk cparams)
    (hD : ProofBuilder.Params.DirectoryAt FrontendAPI.Parameters.dir
      (crypto.directory addr) cparams)
    (h2 : EnumeratedNetwork.Init FrontendImplementation.init cparams st) :
    Invar crypto addr codec cparams st ∧
    ProofBuilder.PublicInit (S := AbstractFrontend.sig
          (Codec.Bytes FrontendAPI.Message →
            AbstractFrontend.PrivateCall Private) Private
          FrontendAPI.Message) cparams
      (AbstractFrontend.Init (Private := Private))
        (aState codec cparams st) := by
  obtain ⟨⟨_, hsig, hpm, hdon⟩, hnodes⟩ := h2
  obtain ⟨pub, hpub⟩ := hAg
  have hsig' : st.sched.signed = ∅ := Finset.card_eq_zero.mp hsig
  have hpm' : st.sched.pendingm = ∅ := Finset.card_eq_zero.mp hpm
  have hdon' : ∀ k, k ∉ st.sched.donet := by
    intro k hk
    rw [Dafny.Map.size_eq_card_keys, Finset.card_eq_zero] at hdon
    have : k ∈ st.sched.donet.keys := by simpa using hk
    rw [hdon] at this; simp at this
  have hget : ∀ i :
      Nat, st.nodes[i]! = Option.map FrontendImplementation.init
      cparams[i]! := by intro i; rw [hnodes, initNodes_get]
  have hlen : st.nodes.length =
      cparams.length := by rw [hnodes]; simp [EnumeratedNetwork.initNodes]
  have hnode : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      ∃ p, HonestNode cparams i p ∧
        st.nodes[i]!.get! = FrontendImplementation.init p := by
    intro i ⟨hi, hs⟩
    rw [hget] at hs ⊢
    cases hp : cparams[i]! with
    | none => rw [hp] at hs; cases hs
    | some p =>
      exact ⟨p, honestNode_iff_getElem!.2 hp, rfl⟩
  have hip : ∀ j, HonestAt st.nodes j → interpretParams st.nodes = pub := by
    intro j hj
    have ht := find_ok st.nodes j hj
    obtain ⟨p, hp, hn⟩ := hnode _ ht
    simp only [interpretParams]
    rw [ite_eq_left ht, hn]
    rw [← hpub _ p hp]
    rfl
  have hST : ∀ id, stepTime st id = 0 := by
    intro id; unfold stepTime; simp [hdon' id]
  have hcl : clocksOf st = Dafny.Map.empty := by
    apply Dafny.Map.ext; intro k
    simp only [clocksOf, Dafny.Map.get?_filter]
    split
    · rw [(Dafny.Map.get?_eq_none_iff _ _).2 (hdon' k)]; rfl
    · rfl
  have hDinit : NodesAtDir crypto addr st := EnumeratedNetwork.NodesAtDirectory.init
      (dirOf := fun n : FrontendImplementation.Node => n.params.dir) hD
      (fun i p hp => (hI i p hp).1)
      (fun _ => rfl) st hnodes
  refine ⟨⟨fun id hid => ?_, ⟨fun k hk => absurd hk (hdon' k),
    fun e he => ?_, fun e i ⟨he, _⟩ => ?_⟩, fun env ⟨he, _⟩ => ?_, hDinit,
    fun _ => ⟨fun e ⟨he, _⟩ => ?_, fun e he => ?_, fun e ⟨he, _⟩ => ?_⟩,
    fun _ => ⟨fun id hid c h r hx _ => ?_, fun id hid i c r hx _ => ?_,
      fun e he _ _ => ?_⟩⟩,
    fun i p hp => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp, hn⟩ := hnode id hid
    rw [hn]
    obtain ⟨a, b⟩ := hI id p hp
    have hpp := hpub id p hp
    simp only [NodeInvar, FrontendImplementation.init, hST, hip id hid]
    refine ⟨by rw [hlen]; exact a, b, by rw [← hpp], by rw [← hpp],
      fun i => ?_, le_refl _, le_refl _, le_refl _,
      fun h => absurd h (lt_irrefl 0), by rw [← hpp]⟩
    simp [FrontendImplementation.Node.issued, Dafny.Map.empty]
  · rw [hpm'] at he; simp at he
  · rw [hpm'] at he; simp at he
  · rw [hsig'] at he; simp at he
  · rw [hpm'] at he; simp at he
  · rw [hpm'] at he; simp at he
  · rw [hpm'] at he; simp at he
  · obtain ⟨p, -, hn⟩ := hnode id hid
    rw [hn] at hx
    simp [FrontendImplementation.init, Dafny.Map.getD, Dafny.Map.empty] at hx
  · obtain ⟨p, -, hn⟩ := hnode id hid
    rw [hn] at hx
    simp [FrontendImplementation.init, NatMap.getD_eq, Dafny.Map.empty] at hx
  · rw [hpm'] at he; simp at he
  · show p.toPublicParameters = interpretParams st.nodes
    have hs : HonestAt st.nodes i := by
      have h1 := hp.lt
      have h2 := hp.isSome
      refine ⟨by rw [hlen]; exact h1, ?_⟩
      rw [hget, honestNode_iff_getElem!.1 hp]; rfl
    rw [hip i hs]
    exact hpub i p hp
  · intro i node hn
    obtain ⟨hi, hs, rfl⟩ := honestNode_iff_get!.1 hn
    rw [(a_nodeAt codec cparams st 0).1] at hi
    rw [(a_nodeAt codec cparams st i).2.1 hi] at hs
    rw [(a_nodeAt codec cparams st i).2.2 ⟨hi, hs⟩]
    obtain ⟨p, _, hn⟩ := hnode i ⟨hi, hs⟩
    rw [hn]
    simp [interpretNodeHelper, FrontendImplementation.init,
      AbstractFrontend.initNode, FrontendImplementation.Node.low,
      interpretIssued, interpretIssuedOf, Dafny.Seq.gen]
  · exact hcl
  · funext kd
    show reachOf codec st kd = none
    simp [reachOf, Dafny.IMap.ofPred, reachCreated, hpm']
  · show repliedOf codec st = ∅
    ext x
    simp [repliedOf, hsig']
  · funext k
    show replyReachOf codec st k = none
    simp [replyReachOf, Dafny.IMap.ofPred, replyCreated, hpm']

theorem query_init {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (id : NodeID) (evt : Event)
    (hAg : ProofBuilder.Params.Agree
      (fun p : FrontendAPI.Parameters => p.toPublicParameters) cparams)
    (hI : FrontendImplementation.implParamsOk cparams)
    (hD : ProofBuilder.Params.DirectoryAt FrontendAPI.Parameters.dir
      (crypto.directory addr) cparams) (h2 : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsStateNodeAt crypto codec cparams
      interpretExtra interpretNode FrontendImplementation.program
        (AbstractFrontend.QueryValid codec (privateCall crypto codec))
      FrontendImplementation.interface st id evt := by
  intro ⟨hinit, hid, hs⟩
  have hinv := (init_ok crypto (addr := addr) codec cparams st hAg hI hD hinit).1
  have hg : st.nodes[id]!.get hs = st.nodes[id]!.get! := Option.get_eq_get! _
  simp only
  rw [hg, FrontendImplementation.interface]
  simp only [EnumeratedNetwork.procedures]
  rw [queryInput_at crypto (addr := addr) st id hinv.2.2.2.1 ⟨hid, hs⟩]
  exact queryOk crypto (addr := addr) codec cparams st id evt _ ⟨hid, hs⟩
    (hinv.1 id ⟨hid, hs⟩).1 (fun _ _ _ => rfl) rfl h2 hinv

theorem query_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (id : NodeID) (evt : Event) (h : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTransitionNodeAt crypto addr codec
      cparams interpretExtra interpretNode (fun _ => interpretTransition crypto addr) (Invar crypto addr)
        FrontendImplementation.program
      (AbstractFrontend.QueryValid codec (privateCall crypto codec))
        FrontendImplementation.interface (fun _ _ => True) st tr id evt :=
      by
  intro ⟨hinv, hid, hs, _⟩ _
  obtain ⟨hinv', hlen, hsome, _, hhon, _⟩ :=
      invar_next crypto (addr := addr) codec cparams st tr hinv
  have hs' : (nextSt crypto addr codec st tr).nodes[id]!.isSome = true := by
    rw [hsome id hid]; exact hs
  have hid' : id < (nextSt crypto addr codec st tr).nodes.length := by
    rw [hlen]; exact hid
  have heq : (nextSt crypto addr codec st tr).nodes[id]! =
      some (nextSt crypto addr codec st tr).nodes[id]!.get! := by
    revert hs'; cases (nextSt crypto addr codec st tr).nodes[id]! <;> simp
  have heq' : (EnumeratedNetwork.nextState crypto
      addr ((FrontendImplementation.program (Env := Buffer)
        (LazySig := LazySignature)).handle codec) st tr).nodes[id]! =
      some (nextSt crypto addr codec st tr).nodes[id]!.get! := heq
  rw [heq']
  dsimp only
  rw [FrontendImplementation.interface]
  simp only [EnumeratedNetwork.procedures]
  rw [← hhon, queryInput_at crypto (addr := addr) _ id hinv'.2.2.2.1 ⟨hid', hs'⟩]
  apply queryOk crypto (addr := addr) codec cparams (nextSt crypto addr codec st tr) id
    evt _ ⟨hid', hs'⟩
    (hinv'.1 id ⟨hid', hs'⟩).1 _ rfl h hinv'
  intro a b c
  rfl

theorem deadline_ok {K : Type} (P : K → Prop) [DecidablePred P]
    (C : K → Finset Nat) (delay time : Nat) (k : K)
    (hk : Dafny.IMap.Mem (Dafny.IMap.ofPred P (fun k => deadlineOf (C k) delay))
        k) (hP : P k → (C k).card > 0 ∧ ∀ x, x ∈ C k → time ≤ x + delay) :
    time ≤
      Dafny.IMap.get (Dafny.IMap.ofPred P (fun k => deadlineOf (C k) delay)) k
      hk := by
  have hp : P k := by
    unfold Dafny.IMap.Mem Dafny.IMap.ofPred at hk
    by_contra h; simp [h] at hk
  obtain ⟨hc, hx⟩ := hP hp
  have hg :
      Dafny.IMap.get (Dafny.IMap.ofPred P (fun k => deadlineOf (C k) delay)) k
      hk = deadlineOf (C k) delay := by
    simp [Dafny.IMap.get, Dafny.IMap.ofPred, hp]
  rw [hg]
  obtain ⟨x, hxm⟩ := Finset.card_pos.1 hc
  exact hx _ (Set_.min_le_and_mem _ x hxm).2

theorem state_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State)
    (hAg : ProofBuilder.Params.Agree
      (fun p : FrontendAPI.Parameters => p.toPublicParameters) cparams)
    (hI : FrontendImplementation.implParamsOk cparams)
    (hD : ProofBuilder.Params.DirectoryAt FrontendAPI.Parameters.dir
      (crypto.directory addr) cparams) :
    ProofBuilder.ReducedConditionsStateAt codec cparams
      interpretExtra interpretNode
      (Invar crypto addr) FrontendImplementation.program
        AbstractFrontend.TickOk
      (ProofBuilder.PublicInit (S := AbstractFrontend.sig
          (Codec.Bytes FrontendAPI.Message →
            AbstractFrontend.PrivateCall Private) Private
          FrontendAPI.Message) cparams
        (AbstractFrontend.Init (Private := Private))) st := by
  refine ⟨fun ⟨hinv, htick⟩ hst => ?_, fun hinit => init_ok crypto (addr := addr) codec
      cparams st hAg hI hD hinit⟩
  have hstab : st.sched.stable = true := hst
  obtain ⟨hmd, htd⟩ := htick
  refine ⟨fun id node hn hsub => ?_, fun id node hn => ?_, fun k hk => ?_,
    fun k hk => ?_⟩
  · obtain ⟨hidA, hsA, rfl⟩ := honestNode_iff_get!.1 hn
    have hA := a_nodeAt codec cparams st id
    have hid1 : id < st.nodes.length := by rw [← hA.1]; exact hidA
    have hid2 : st.nodes[id]!.isSome = true := by rw [← hA.2.1 hid1]; exact hsA
    have hg : (ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st).nodes[id]!.get! = interpretNodeHelper st.nodes[id]!.get! :=
      hA.2.2 ⟨hid1, hid2⟩
    rw [hg] at hsub ⊢
    have hn := hinv.1 id ⟨hid1, hid2⟩
    have ht := hn.2.2.2.2.2.2.2.2.1 hsub
    obtain ⟨hd1, hd2⟩ := htd id ⟨hstab, hid1⟩
    show st.sched.time ≤ st.nodes[id]!.get!.time + st.sched.delay
    rw [ht]
    unfold stepTime
    simp only [hd1, ↓reduceIte]
    exact hd2
  · obtain ⟨hidA, hsA, -⟩ := honestNode_iff_get!.1 hn
    have hA := a_nodeAt codec cparams st id
    have hid1 : id < st.nodes.length := by rw [← hA.1]; exact hidA
    have hid2 : st.nodes[id]!.isSome = true := by rw [← hA.2.1 hid1]; exact hsA
    obtain ⟨hd1, hd2⟩ := htd id ⟨hstab, hid1⟩
    have hH : HonestAt st.nodes id := ⟨hid1, hid2⟩
    have hm : id ∈ clocksOf st := by
      simp only [clocksOf, Dafny.Map.mem_filter, decide_eq_true_eq]
      exact ⟨hd1, hH⟩
    refine ⟨hm, ?_⟩
    have hgv : (clocksOf st).get id hm = st.sched.donet.get! id := by
      rw [Dafny.Map.get_eq_get!]
      simp only [Dafny.Map.get!, clocksOf, Dafny.Map.get?_filter,
          decide_eq_true_eq]
      simp only [hH, ↓reduceIte]
    show st.sched.time ≤ (clocksOf st).get id hm + st.sched.delay
    rw [hgv]; exact hd2
  · refine deadline_ok _ (fun kd : Key × NodeID =>
      reachCreated codec st.sched.pendingm kd.1 kd.2) _ _ k hk
          (fun hp => ⟨hp.2, fun x hx => ?_⟩)
    obtain ⟨e, he, hed, -, -, hec⟩ := (reachCreated_in codec _ _ _ _).1 hx
    rw [← hec]
    exact hmd e ⟨he, by rw [hed]; exact hp.1.1⟩
  · refine deadline_ok _ (fun k : NodeID × NodeID × FrontendAPI.Counter =>
      replyCreated codec st.sched.pendingm k) _ _ k hk
          (fun hp => ⟨hp.2, fun x hx => ?_⟩)
    obtain ⟨e, he, hed, -, -, hec⟩ := (replyCreated_in codec _ _ _).1 hx
    rw [← hec]
    exact hmd e ⟨he, by rw [hed]; exact hp.1.1⟩

end FrontendRemoveNetwork
