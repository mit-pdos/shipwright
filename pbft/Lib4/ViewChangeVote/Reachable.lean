import Framework.Link.Spec
import Lib4.ViewChangeVote.ReachableQuery
import Lib4.ViewChangeVote.ReachableTask
import Framework.Linkaux.OkFrom

open Runtime (NodeID Signature)
open ProtocolDefinitions (ViewValue ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace ViewChangeRemoveNetwork

private theorem initNode_fields
    (cparams : List (Option ViewChangeVoteAPI.Parameters))
    (st : ViewChangeNetwork.State)
    (h : st.nodes = EnumeratedNetwork.initNodes ViewChangeVoteImplementation.init cparams)
    (i : Nat) (hs : st.nodes[i]!.isSome) :
    st.nodes[i]!.get!.send = none ∧ st.nodes[i]!.get!.vproof = none ∧
      st.nodes[i]!.get!.votes = Dafny.Map.empty := by
  have hi : i < st.nodes.length := by
    by_contra hc
    rw [getElem!_neg st.nodes i (by simpa using hc)] at hs
    exact absurd hs (by decide)
  have hi' : i < cparams.length := by
    rw [h] at hi; simpa [EnumeratedNetwork.initNodes] using hi
  rw [getElem!_pos _ i hi] at hs ⊢
  simp only [h, EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
      at hs ⊢
  rcases hp : cparams[i]'hi' with _ | p
  · simp [hp] at hs
  · simp [ViewChangeVoteImplementation.init]

theorem reachable_state_node {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (cparams : List (Option ViewChangeVoteAPI.Parameters))
    (h1 : ParamsFull cparams) (h2 : Codec.Invertible codec)
    (hD : ∀ st : ViewChangeNetwork.State,
      EnumeratedNetwork.Init ViewChangeVoteImplementation.init cparams st →
      NodesAtDir crypto addr st) :
    let rte := ViewChangeRemoveNetwork.refinement crypto addr
    let vx := AbstractViewChangeVote.spec (Private := Private)
      (Message := ViewChangeVoteImplementation.Message) (Nonce := Nonce)
    ProofBuilder.ReducedConditionsStateNode
      crypto codec cparams rte.refst rte.refn
        ViewChangeVoteImplementation.program
          (vx.Qyp crypto codec (validator crypto))
      ViewChangeVoteImplementation.interface := by
  intro rte vx st id evt h
  rcases h with ⟨hinit, hid, hsome⟩
  have hinv : Invar crypto codec cparams st :=
    ((reachable_state crypto codec cparams st h2 h1).2 hinit).1
  have hgn : st.nodes[id]! = some st.nodes[id]!.get! := by
    rcases h : st.nodes[id]! with _ | n
    · rw [h] at hsome; cases hsome
    · rfl
  simp only [Option.get_eq_get!, EnumeratedNetwork.procedures,
    interface_procedures_at crypto (addr := addr) codec st (hD st hinit) id _ hgn]
  simp only [rte, vx, ViewChangeRemoveNetwork.refinement,
      AbstractViewChangeVote.spec, AbstractViewChangeVote.QueryValid,
    AbstractViewChangeVote.QueryValidHelper]
  set time :=
      (if id ∈ st.sched.donet then st.sched.donet.get! id else 0) with htime
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st
    with hast
  set node := st.nodes[id]!.get! with hnode
  have hnodes :
      ast.nodes = ProofBuilder.interpretNodes interpretNode codec cparams st :=
      rfl
  have hanode :
      ast.nodes[id]! = some (interpretNode codec cparams st id node) := by
    rw [hnodes, interpretNodes_get codec cparams st id hid]
    rcases hn : st.nodes[id]! with _ | n
    · simp [hn] at hsome
    · simp [hnode, hn]
  have hni : NodeInvar crypto codec st id node :=
    (show InvarHelper crypto codec cparams st from hinv).1 id ⟨hid, hsome⟩
  have hsm : Quorum.supermajority st.nodes.length
      (Partition.count (AbstractViewChangeVote.seqHonest st.nodes)) :=
    (show InvarHelper crypto codec cparams st from hinv).2.2.2
  have hasome : ast.nodes[id]!.isSome = true := by rw [hanode]; rfl
  have hid' : id < ast.nodes.length := by
    rw [hnodes]; simpa [ProofBuilder.interpretNodes] using hid
  refine ⟨?_, (forall_honestNode_iff_get! _ _ _).2 fun _ =>
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    privateViewProofCheckMonotonic_ok crypto codec,
    voteNewCertificateEquivalent_ok codec,
      addPrepareCertificateEquivalent_ok crypto codec⟩
  · exact hni.2.1
  · intro ccheck pfcheck
    obtain ⟨hsend0, hvp0, hvotes0⟩ :=
        initNode_fields cparams st hinit.2 id hsome
    have hsize : node.params.size = st.nodes.length := hni.2.2.1
    rw [← hnode] at hsend0 hvp0 hvotes0
    simp only [AbstractViewChangeVote.NowEnterViewOkAt,
      AbstractViewChangeVote.proxy, hanode,
      Option.get!_some, interpretNode,
      ViewChangeVoteImplementation.interfaceHelper,
        ViewChangeVoteImplementation.checkEnterView,
      ViewChangeVoteImplementation.checkEnterViewHelper, hvp0]
    rcases evt with _ | _ | ⟨msg, sigs⟩
    · simp [RuntimeLibrary.futureNone]
    · simp [RuntimeLibrary.futureNone]
    · have hsig : st.sched.signed = ∅ := Finset.card_eq_zero.1 hinit.1.2.1
      have hlen : ast.nodes.length = st.nodes.length := by
        rw [hnodes]; simp [ProofBuilder.interpretNodes]
      rcases hd : codec.dec msg with _ | ⟨pc | ⟨src, raw, proof⟩⟩
      · simp [hd, AbstractViewChangeVote.AcceptVote, RuntimeLibrary.futureNone]
      · simp [hd, AbstractViewChangeVote.AcceptVote,
          RuntimeLibrary.futureNone, validator, decodeVoteAnyway]
      rcases hr : codec.dec raw with _ | ⟨pcert | _⟩
      · simp [hd, hr, AbstractViewChangeVote.AcceptVote,
          RuntimeLibrary.futureNone, validator, decodeVoteAnyway]
      · by_cases hl : sigs.length = 1
        swap
        · simp [hd, hr, hl, AbstractViewChangeVote.AcceptVote,
            RuntimeLibrary.futureNone, validator, decodeVoteAnyway]
        obtain ⟨sig, rfl⟩ := List.length_eq_one_iff.1 hl
        by_cases hv : EnumeratedNetwork.ValidSig crypto src raw sig
        swap
        · simp [hd, hr, AbstractViewChangeVote.AcceptVote, validator,
            decodeVoteAnyway, hv, EnumeratedNetwork.verify]
          split_ifs <;> simp [RuntimeLibrary.futureNone]
        by_cases hs : src < st.nodes.length
        swap
        · simp [hd, hr, AbstractViewChangeVote.AcceptVote,
            RuntimeLibrary.futureNone,
            validator, decodeVoteAnyway, hv, hsize, hs, hlen]
        have hasrc := interpretNodes_get codec cparams st src hs
        rw [← hnodes] at hasrc
        have hhl : (EnumeratedNetwork.honestNodes st.nodes).length = st.nodes.length := by
          simp [EnumeratedNetwork.honestNodes]
        have hh : (EnumeratedNetwork.honestNodes st.nodes)[src]! =
            st.nodes[src]!.isSome := by
          rw [getElem!_pos _ src (by simpa [EnumeratedNetwork.honestNodes] using hs),
              getElem!_pos _ src hs]
          simp [EnumeratedNetwork.honestNodes]
        rcases hns : st.nodes[src]! with _ | n
        · rw [hns] at hasrc hh
          simp only at hasrc
          have hasrc' : ∀ h, ast.nodes[src]'h = none := by
            intro h; rw [← getElem!_pos ast.nodes src h]; exact hasrc
          have hh' : ∀ h, (EnumeratedNetwork.honestNodes st.nodes)[src]'h = false := by
            intro h; rw [← getElem!_pos _ src h]; exact hh
          simp [hd, hr, AbstractViewChangeVote.AcceptVote, validator,
            decodeVoteAnyway, hv,
            hsize, hs, hasrc', hh', hhl, hlen, Dafny.Map.empty,
            AbstractViewChangeVote.MessageEnterOk, EnumeratedNetwork.verify, hsig,
            hvotes0]
          intro hp; simp [hp]
        · have hsn :=
              (initNode_fields cparams st hinit.2 src (by rw [hns]; rfl)).1
          rw [hns] at hasrc hh hsn
          simp only at hasrc
          have hasrc' : ∀ h, ast.nodes[src]'h =
              some (interpretNode codec cparams st src n) := by
            intro h; rw [← getElem!_pos ast.nodes src h]; exact hasrc
          have hh' : ∀ h, (EnumeratedNetwork.honestNodes st.nodes)[src]'h = true := by
            intro h; rw [← getElem!_pos _ src h]; exact hh
          simp at hsn
          simp [hd, hr, AbstractViewChangeVote.AcceptVote, validator,
            decodeVoteAnyway, hv,
            hsize, hs, hasrc', hh', hhl, hlen, Dafny.Map.empty,
            AbstractViewChangeVote.MessageEnterOk, EnumeratedNetwork.verify, hsig,
            hvotes0, interpretNode, hsn]
      · simp [hd, hr, AbstractViewChangeVote.AcceptVote,
          RuntimeLibrary.futureNone, validator, decodeVoteAnyway]
  · intro ccheck pfcheck pcertx
    have hc :=
      now_sendable_message_correspondence crypto (addr := addr) codec cparams st time id
      evt ccheck pfcheck (fun c => ccheck c ()) h2 hinv ⟨hid, hsome⟩ hasome
    have hpc : ast.extra.pcerts = ∅ := by
      show interpretPrepareCertificates st.nodes = ∅
      unfold interpretPrepareCertificates
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨i, ⟨_, _, his⟩, hp⟩ := hp
      rw [(initNode_fields cparams st hinit.2 i his).2.2] at hp
      simp [Dafny.Map.empty] at hp
    have hcons : AbstractViewChangeVote.CheckPrepareCertificateConsistent
        (fun c => ccheck c ()) ast.extra.pcerts := by
      rw [hpc]; intro p hp; simp at hp
    refine ⟨hc.1, fun hs => ?_⟩
    exfalso
    cases evt with
    | message msg sigs =>
      have h4 := hc.2.2.2 ⟨hs, fun _ => rfl, hcons⟩
      have hn : ∀ vp, extractPrepareCertificate crypto codec
          (interpretPrivate st.nodes st.sched.signed) (fun c => ccheck c ())
            vp = none := by
        intro vp
        exact Option.isNone_iff_eq_none.1
          (init_no_view_certificate crypto codec st _ vp hinit.1.2.1 hsm)
      have h41 := h4.1
      simp only [validator] at h41
      rw [show ast.extra.priv = interpretPrivate st.nodes st.sched.signed from
           rfl, hn] at h41
      simp at h41
    | interrupt => simp [ViewChangeVoteImplementation.interfaceHelper,
                    ViewChangeVoteImplementation.checkSendableMessage,
        ViewChangeVoteImplementation.checkSendableMessageHelper,
          RuntimeLibrary.futureNone] at hs
    | timeout t => simp [ViewChangeVoteImplementation.interfaceHelper,
                    ViewChangeVoteImplementation.checkSendableMessage,
        ViewChangeVoteImplementation.checkSendableMessageHelper,
          RuntimeLibrary.futureNone] at hs
  · rw [hanode]; rfl
  · rw [hanode]; rfl
  · rw [hanode]; rfl
  · exact checkViewProofLocalizes_correspondence crypto (addr := addr) codec cparams st
      time id evt h2 hinv ⟨hid, hsome⟩ hasome
  · exact checkViewProofSecure crypto codec cparams st h2 hinv

theorem reachable_queryValidCompatible {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (cparams : List (Option ViewChangeVoteAPI.Parameters))
    (h1 : ParamsFull cparams) (h2 : Codec.Invertible codec) :
    let vx := AbstractViewChangeVote.spec (Private := Private)
     (Message := ViewChangeVoteImplementation.Message) (Nonce := Nonce)
    ProofBuilder.QueryValidCompatible vx.Eqvqy
      (vx.Qyp crypto codec (validator crypto)) := by
  have _ := h1
  have _ := h2
  intro vx st id evt qy qy' heq
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := heq
  have hp : ∀ c : ViewChangeVoteAPI.CheckPrepareCertificateQ,
      AbstractViewChangeVote.CheckPrepareCertificateEquivalence c c :=
        fun _ _ => rfl
  have hv : ∀ c : ViewChangeVoteAPI.CheckViewProofQ,
      AbstractViewChangeVote.CheckViewProofEquivalence c c := fun _ _ => rfl
  have f4 : ∀ c p, qy.nowEnterView c p () = qy'.nowEnterView c p () :=
    fun c p => e4 c c p p ⟨hp c, hv p⟩
  have f5 : ∀ c p, qy.nowSendableMessage c p () =
      qy'.nowSendableMessage c p () := fun c p => e5 c c p p ⟨hp c, hv p⟩
  have f7 : ∀ c pf, qy.checkReceivedMessage c pf () =
      qy'.checkReceivedMessage c pf () := fun c pf => e7 c c (hp c) pf
  simp only [vx, AbstractViewChangeVote.spec, AbstractViewChangeVote.QueryValid,
    AbstractViewChangeVote.QueryValidHelper,
      AbstractViewChangeVote.NowEnterViewOk,
    AbstractViewChangeVote.NowSendableMessageOk,
      AbstractViewChangeVote.CheckReceivedMessageOk,
    AbstractViewChangeVote.CheckViewProofLocalizes, f4, f5, f7, e1, e2, e3, e6]

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (cparams : List (Option ViewChangeVoteAPI.Parameters)) :
    ProofBuilder.Params.Agree
        (fun p : ViewChangeVoteAPI.Parameters => p.toPublicParameters)
        cparams ∧ Codec.Invertible codec →
          ViewChangeVoteImplementation.implParamsOkAt (crypto.directory addr) cparams →
      AbstractViewChangeVote.Reachable (validator crypto) crypto addr codec cparams
        (refinementP crypto addr) ViewChangeVoteImplementation.program
          ViewChangeVoteImplementation.interface := by
  rintro ⟨hag, hinv⟩ ⟨hI, hdir⟩
  have hok := ParamsFull.of_agree hag hI
  have hDinit : ∀ st : ViewChangeNetwork.State,
      EnumeratedNetwork.Init ViewChangeVoteImplementation.init cparams st →
      NodesAtDir crypto addr st := fun st hinit =>
    EnumeratedNetwork.NodesAtDirectory.init
      (dirOf := fun n : ViewChangeVoteImplementation.Node LazySignature =>
        n.params.dir) hdir (fun i p hp => (hI.1 i p hp).1) (fun _ => rfl) st
      hinit.2
  refine ⟨Orders.natNat_spec, reachable_equivalence_relation,
    reachable_queryValidCompatible crypto codec cparams hok hinv,
    programHandleValid crypto codec, ?_, reachable_state_node crypto (addr := addr) codec
      cparams hok hinv hDinit,
    ?_, ?_, ?_⟩
  ·
    intro st
    have h := reachable_state crypto codec cparams st hinv hok
    exact ⟨fun ht => h.1 ⟨ht.1.1, ht.2⟩,
      fun hinit => ⟨⟨(h.2 hinit).1, hDinit st hinit⟩, (h.2 hinit).2⟩⟩
  ·
    intro st tr ⟨⟨hI, hD⟩, hcs⟩
    exact ⟨⟨reachable_invar crypto (addr := addr) codec cparams st tr hinv hI hD,
        nodesAtDir_next crypto (addr := addr) codec st tr hD⟩,
      reachable_extra_next crypto (addr := addr) codec cparams st tr hinv hI hD hcs,
      reachable_node_next crypto (addr := addr) codec cparams st tr hinv hI hD⟩
  ·
    intro st tr id evt
    exact reachable_query_next crypto (addr := addr) codec cparams st tr id evt hinv
  ·
    intro atask st tr
    exact reachable_task crypto (addr := addr) codec cparams atask st tr hinv

theorem append_shape (a : Codec.BytesT) (b : Codec.BytesT) (c : Codec.BytesT)
    (d : Codec.BytesT) (e : Codec.BytesT) (f : Codec.BytesT) :
    ((((a ++ b) ++ c) ++ d) ++ e) ++ f =
      a ++ (b ++ (c ++ (d ++ (e ++ f)))) := by
  simp only [ByteArray.append_assoc]

theorem voters_lossless (voters : List (NodeID × Signature))
    (suffix : Codec.BytesT) : ProtocolDefinitions.decodeVoters
      (ProtocolDefinitions.encodeVoters voters ++ suffix) =
      (voters, suffix) := by
  induction voters with
  | nil =>
    rw [ProtocolDefinitions.encodeVoters, ProtocolDefinitions.decodeVoters];
        simp
  | cons v vs ih =>
    rw [ProtocolDefinitions.encodeVoters, ProtocolDefinitions.decodeVoters]
    simp [ih]

theorem append_shape7 (a : Codec.BytesT) (b : Codec.BytesT) (c : Codec.BytesT)
    (d : Codec.BytesT) (e : Codec.BytesT) (f : Codec.BytesT) (g : Codec.BytesT)
    (h : Codec.BytesT) : ((((((a ++ b) ++ c) ++ d) ++ e) ++ f) ++ g) ++ h =
      a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g ++ h)))))) := by
  simp only [ByteArray.append_assoc]

theorem voter_records_lossless
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (voters : List (NodeID × ViewChangeVoteImplementation.Record))
    (suffix : Codec.BytesT) (h : CertificateRecordsWellFormed codec voters) :
    ViewChangeVoteImplementation.decodeVoterRecords codec
        (ViewChangeVoteImplementation.encodeVoterRecords voters ++ suffix) =
      some (voters, suffix) :=
  voter_records_lossless_aux codec voters suffix h

theorem valueCertificate_invertible (cert : ValueCertificate) :
    ProtocolDefinitions.decodeValueCertificate
      (ProtocolDefinitions.encodeValueCertificate cert) = some cert := by
  unfold ProtocolDefinitions.decodeValueCertificate
      ProtocolDefinitions.encodeValueCertificate
  simp only [ByteArray.append_assoc, decodeNat_encodeNat, voters_lossless]

theorem append_shape5 (a : Codec.BytesT) (b : Codec.BytesT) (c : Codec.BytesT)
    (d : Codec.BytesT) (e : Codec.BytesT) :
    (((a ++ b) ++ c) ++ d) ++ e = a ++ (b ++ (c ++ (d ++ e))) := by
  simp only [ByteArray.append_assoc]

theorem messageCodec_invertible (msg : ViewChangeVoteImplementation.Message) :
    ViewChangeVoteImplementation.decodeMessage
      (ViewChangeVoteImplementation.encodeMessage msg) = some msg := by
  cases msg with
  | rawVote pcert =>
    cases pcert with
    | none => rfl
    | some c =>
      simp [ViewChangeVoteImplementation.encodeMessage,
        ViewChangeVoteImplementation.decodeMessage, valueCertificate_invertible]
      omega
  | vote src raw proof =>
    have := StreamCodec.size_encodeNat_pos src
    simp [ViewChangeVoteImplementation.encodeMessage,
      ViewChangeVoteImplementation.decodeMessage]
    omega

theorem codec_invertible :
    Codec.Invertible ViewChangeVoteImplementation.messageCodec := by
  intro msg
  simp [Codec.invertibleFor, ViewChangeVoteImplementation.messageCodec,
      messageCodec_invertible]

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf (ViewChangeVoteImplementation.Node LazySignature)
        Nonce (Nat × Nat) (AbstractViewChangeVote.sig
        (Codec.Bytes ViewChangeVoteImplementation.Message →
        AbstractViewChangeVote.PrivateCall Private) Private
          ViewChangeVoteImplementation.Message) :=
  { prog := ViewChangeVoteImplementation.leaf,
    spec := AbstractViewChangeVote.proofSpec,
    priv := validator,
    rte := refinementP,
    ImplParamsOk := ViewChangeVoteImplementation.implParamsOkAt,
    ContextStep := AbstractViewChangeVote.contextStep }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨codec_invertible, ?_, ?_, ?_⟩
  ·
    intro codec params input hto
    rcases input with ⟨sys, env, ctx, evt⟩
    cases evt with
    | timeout time => rfl
    | interrupt => exact hto.elim
    | message msg sigs => exact hto.elim
  ·
    intro params node hemp
    simpa
      [proof, ProofBuilder.networkProgram, ViewChangeVoteImplementation.leaf,
      ViewChangeVoteImplementation.empty] using hemp
  · intro crypto addr codec params hI hok
    exact reachable crypto (addr := addr) codec params hok hI

theorem proof_from {Nonce : Type} :
    ProofBuilderImplementation.LeafFrom ProofBuilder.Params.UI
      (proof (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h => ViewChangeVoteImplementation.implParamsOk_of_ui h⟩

end ViewChangeRemoveNetwork
