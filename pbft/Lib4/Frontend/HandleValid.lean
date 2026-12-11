import Lib4.Frontend.Deadlines

open Runtime (NodeID Time Event Signature Signer)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace FrontendRemoveNetwork

theorem verify_filter {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (a : NodeID) (b : Runtime.Message)
    (c : Signature) (h : (codec.dec b).isSome = true) :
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

theorem routed_ownTxs_valid (codec : Codec.Bytes FrontendAPI.Message)
    (ρ : NodeID → Option NodeID)
    (iss : Dafny.Map FrontendAPI.Counter Runtime.Message) (id : NodeID)
    (size : List NodeID) (lo hi : Nat) :
    TxEncodingValid codec (routed ρ (ownTxs codec iss id size lo hi)) := by
  intro tx htx
  obtain ⟨t', ht', -, hm, hs⟩ := (mem_routed _ _ _).1 htx
  simp only [ownTxs, Finset.mem_image] at ht'
  obtain ⟨cd, -, rfl⟩ := ht'
  refine ⟨⟨_, hm.symm⟩, fun i hi => ?_⟩
  have hs' : tx.sigs = [reqRaw codec iss cd.1] := hs
  have hi0 : i = 0 := by rw [hs'] at hi; simp at hi; omega
  subst hi0
  simp only [hs', List.getElem_cons_zero]
  exact ⟨_, rfl⟩

theorem routed_ownTxsTo_valid (codec : Codec.Bytes FrontendAPI.Message)
    (ρ : NodeID → Option NodeID)
    (iss : Dafny.Map FrontendAPI.Counter Runtime.Message) (id : NodeID)
    (lo hi : Nat) (d : NodeID) :
    TxEncodingValid codec (routed ρ (ownTxsTo codec iss id lo hi d)) := by
  intro tx htx
  obtain ⟨t', ht', -, hm, hs⟩ := (mem_routed _ _ _).1 htx
  simp only [ownTxsTo, Finset.mem_image] at ht'
  obtain ⟨c, -, rfl⟩ := ht'
  refine ⟨⟨_, hm.symm⟩, fun i hi => ?_⟩
  have hs' : tx.sigs = [reqRaw codec iss c] := hs
  have hi0 : i = 0 := by rw [hs'] at hi; simp at hi; omega
  subst hi0
  simp only [hs', List.getElem_cons_zero]
  exact ⟨_, rfl⟩

theorem valid_ite (codec : Codec.Bytes FrontendAPI.Message)
    (c : Prop) [Decidable c] (X : TxBuf) (h : TxEncodingValid codec X) :
    TxEncodingValid codec (if c then X else ∅) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact h
  · rw [ite_eq_right hc]; intro tx htx; simp at htx

theorem readReply_congr (codec : Codec.Bytes FrontendAPI.Message)
    (size : Nat) (v v' : Verifier)
    (hv : ∀ a b c, (codec.dec b).isSome = true → v a b c () = v' a b c ())
    (msg : Runtime.Message) (sigs : List Signature) :
    FrontendImplementation.readReply codec size v msg sigs =
      FrontendImplementation.readReply codec size v' msg sigs := by
  unfold FrontendImplementation.readReply
  split
  · split
    · split
      · next hr =>
        split
        · rw [hv _ _ _ (by simp [hr])]
        · rfl
      · rfl
    · rfl
  · rfl

theorem readReplyEvt_congr (codec : Codec.Bytes FrontendAPI.Message)
    (size : Nat) (v v' : Verifier)
    (hv : ∀ a b c, (codec.dec b).isSome = true → v a b c () = v' a b c ())
    (evt : Event) :
    FrontendImplementation.readReplyEvt codec size v evt =
      FrontendImplementation.readReplyEvt codec size v' evt := by
  cases evt with
  | message msg sigs => exact readReply_congr codec size v v' hv msg sigs
  | _ => rfl

theorem readReplyRel_congr (codec : Codec.Bytes FrontendAPI.Message)
    (size : Nat) (v v' : Verifier)
    (hv : ∀ a b c, (codec.dec b).isSome = true → v a b c () = v' a b c ())
    (self : Nat) (notified submitted : FrontendAPI.Counter)
    (replies : FrontendAPI.Replies) (evt : Event) :
    FrontendImplementation.readReplyRel codec size v self notified submitted
        replies evt =
      FrontendImplementation.readReplyRel codec size v' self notified submitted
        replies evt := by
  unfold FrontendImplementation.readReplyRel
  split
  · split
    · split
      · next hr =>
        split
        · split
          · rw [hv _ _ _ (by simp [hr])]
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

theorem rereply_congr (codec : Codec.Bytes FrontendAPI.Message)
    (size : Nat) (v v' : Verifier)
    (hv : ∀ a b c, (codec.dec b).isSome = true → v a b c () = v' a b c ())
    (kept : FrontendAPI.Kept) (evt : Event) :
    FrontendImplementation.rereply codec size v kept evt =
      FrontendImplementation.rereply codec size v' kept evt := by
  unfold FrontendImplementation.rereply
  split
  · split
    · split
      · split
        · next hr =>
          split
          · split
            · rw [hv _ _ _ (by simp [hr])]
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

theorem replyStep_verify {Env : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (node0 node1 : FrontendImplementation.Node)
    (input : NodeRuntime.Input Env FrontendAPI.Context LazySignature)
    (env : Env) (vf : Verifier)
    (hv : ∀ a b c, (codec.dec b).isSome = true →
      input.sys.verify a b c () = vf a b c ()) :
    FrontendImplementation.replyStep codec node0 node1 input env =
      FrontendImplementation.replyStep codec node0 node1
        { input with sys := { input.sys with verify := vf } } env := by
  unfold FrontendImplementation.replyStep FrontendImplementation.replyNode
    FrontendImplementation.replyEnv FrontendImplementation.collectEvt
    FrontendImplementation.viewEvt
  rw [rereply_congr codec _ _ vf hv, readReplyEvt_congr codec _ _ vf hv,
    readReplyRel_congr codec _ _ vf hv]
  rfl

theorem collectEvt_verify {Env : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (node0 : FrontendImplementation.Node)
    (input : NodeRuntime.Input Env FrontendAPI.Context LazySignature)
    (vf : Verifier)
    (hv : ∀ a b c, (codec.dec b).isSome = true →
      input.sys.verify a b c () = vf a b c ()) :
    FrontendImplementation.collectEvt codec node0 input =
      FrontendImplementation.collectEvt codec node0
        { input with sys := { input.sys with verify := vf } } := by
  unfold FrontendImplementation.collectEvt
  rw [readReplyEvt_congr codec _ _ vf hv]

theorem routed_replyBuf_valid (codec : Codec.Bytes FrontendAPI.Message)
    (ρ : NodeID → Option NodeID) (node0 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input TxBuf FrontendAPI.Context LazySignature) :
    TxEncodingValid codec (routed ρ (replyBuf codec node0 rt)) := by
  intro tx htx
  obtain ⟨t', ht', -, hm, hs⟩ := (mem_routed _ _ _).1 htx
  obtain ⟨-, hk⟩ := replyBuf_mem codec node0 rt t' ht'
  have he : ∃ kr, t' = replyTx codec node0.params.id (rt.ctx.epoch ()) kr := by
    rcases hk with ⟨kr, -, e⟩ | ⟨kr, -, e⟩ <;> exact ⟨kr, e⟩
  obtain ⟨kr, rfl⟩ := he
  refine ⟨⟨_, hm.symm⟩, fun i hi => ?_⟩
  have hs' : tx.sigs = [repRaw codec (rt.ctx.epoch ()) kr] := hs
  have hi0 : i = 0 := by rw [hs'] at hi; simp at hi; omega
  subst hi0
  simp only [hs', List.getElem_cons_zero]
  exact ⟨_, rfl⟩

theorem own_valid_ids (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature) {ρ : NodeID → Option NodeID}
    (hns : NetSys ρ sys) (vf : Verifier) (ictx : FrontendAPI.Context)
    (evt : Event) (e : Nat) :
    let input : NodeRuntime.Input TxBuf FrontendAPI.Context LazySignature :=
      ⟨sys, ∅, ictx, evt⟩
    TxEncodingValid codec (FrontendImplementation.ownStep codec node input e).2 ∧
    FrontendImplementation.ownStep codec node input e =
      FrontendImplementation.ownStep codec node
        { input with sys := { input.sys with verify := vf } } e := by
  intro input
  have hns' : NetSys ρ { sys with verify := vf } := ⟨hns.1, hns.2⟩
  rcases evt with _ | etime | ⟨m, s⟩
  · have hA := handle_other codec node input hns rfl (fun t h => by cases h) e
    have hB := handle_other codec node
      { input with sys := { input.sys with verify := vf } } hns' rfl
      (fun t h => by cases h) e
    refine ⟨?_, ?_⟩
    · rw [hA]; exact routed_ownTxsTo_valid codec ρ _ _ _ _ _
    · rw [hA, hB]
  · have hA := handle_timeout codec node input hns rfl etime rfl e
    have hB := handle_timeout codec node
      { input with sys := { input.sys with verify := vf } } hns' rfl etime rfl e
    refine ⟨?_, ?_⟩
    · rw [hA]
      by_cases hi : FrontendImplementation.idle node = true
      · rw [ite_eq_left hi]; intro tx htx; simp at htx
      · rw [ite_eq_right hi]
        dsimp only
        apply valid_ite
        exact routed_ownTxs_valid codec ρ _ _ _ _ _
    · rw [hA, hB]
  · have hA := handle_other codec node input hns rfl (fun t h => by cases h) e
    have hB := handle_other codec node
      { input with sys := { input.sys with verify := vf } } hns' rfl
      (fun t h => by cases h) e
    refine ⟨?_, ?_⟩
    · rw [hA]; exact routed_ownTxsTo_valid codec ρ _ _ _ _ _
    · rw [hA, hB]

theorem handle_valid_ids (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature) {ρ : NodeID → Option NodeID}
    (hns : NetSys ρ sys) (vf : Verifier)
    (hv : ∀ a b c, (codec.dec b).isSome = true → sys.verify a b c () = vf a b c ())
    (ictx : FrontendAPI.Context) (evt : Event) :
    let input : NodeRuntime.Input TxBuf FrontendAPI.Context LazySignature :=
      ⟨sys, ∅, ictx, evt⟩
    TxEncodingValid codec (FrontendImplementation.handleHelper codec node input).2 ∧
    FrontendImplementation.handleHelper codec node input =
      FrontendImplementation.handleHelper codec node
        { input with sys := { input.sys with verify := vf } } := by
  intro input
  have hns' : NetSys ρ { sys with verify := vf } := ⟨hns.1, hns.2⟩
  have hO := own_valid_ids codec node sys hns vf ictx evt
  simp only at hO
  refine ⟨?_, ?_⟩
  · rw [FrontendImplementation.handleHelper_eq]
    unfold FrontendImplementation.replyStep
    rw [replyEnv_spec codec node input _ hns]
    intro tx htx
    rcases Finset.mem_union.1 htx with h | h
    · exact (hO _).1 tx h
    · exact routed_replyBuf_valid codec ρ node input tx h
  · rw [FrontendImplementation.handleHelper_eq, FrontendImplementation.handleHelper_eq,
      ← collectEvt_verify codec node input vf hv]
    have hn : FrontendImplementation.notifiedOf node
        { input with sys := { input.sys with verify := vf } } =
        FrontendImplementation.notifiedOf node input := rfl
    rw [hn, ← (hO _).2]
    exact replyStep_verify codec node _ input _ vf hv

theorem interfaceHelper_ext (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node) (sign : Signer LazySignature)
    (evt : Event) (hash : Runtime.Hasher) (v v' : Verifier)
    (hv : ∀ a b c, (codec.dec b).isSome = true → v a b c () = v' a b c ()) :
    FrontendImplementation.interfaceHelper codec node
        { sys := { sign := sign, verify := v, hash := hash }, evt := evt } =
      FrontendImplementation.interfaceHelper codec node
        { sys := { sign := sign, verify := v', hash := hash }, evt := evt } := by
  have hF : ∀ a b c, (codec.dec b).isSome = true → v a b c = v' a b c :=
    fun a b c hb => Runtime.Future.ext (funext (fun u => by cases u; exact hv a b c hb))
  unfold FrontendImplementation.interfaceHelper
  congr 1
  · funext u
    unfold FrontendImplementation.ingress
    cases evt with
    | message emsg esigs =>
      dsimp only
      split
      · rcases codec.dec emsg with _ | ⟨src, raw⟩ | _ <;> try rfl
        dsimp only
        rcases hr : codec.dec raw with _ | _ | ⟨cnt, pay⟩ <;> try rfl
        dsimp only
        split
        · rfl
        · rw [hF _ _ _ (by simp [hr])]
      · rfl
    | _ => rfl
  · funext p; ext u : 2
    unfold FrontendImplementation.checkRequest
    split
    · rfl
    · rcases RuntimeLibrary.unpackPair p with _ | ⟨m, sig⟩
      · rfl
      · dsimp only
        rcases codec.dec m with _ | ⟨src, raw⟩ | _ <;> try rfl
        dsimp only
        rcases hr : codec.dec raw with _ | _ | ⟨cnt, pay⟩ <;> try rfl
        dsimp only
        split
        · rfl
        · simp only [RuntimeLibrary.FutureOption.get_guard,
            hv src raw sig (by simp [hr])]
  · funext p
    unfold FrontendImplementation.readRequest
    split
    · rfl
    · rcases RuntimeLibrary.unpackPair p with _ | ⟨m, sig⟩
      · rfl
      · dsimp only
        rcases codec.dec m with _ | ⟨src, raw⟩ | _ <;> try rfl
        dsimp only
        rcases hr : codec.dec raw with _ | _ | ⟨cnt, pay⟩ <;> try rfl
        dsimp only
        split
        · rfl
        · rw [hF _ _ _ (by simp [hr])]
  · funext u
    unfold FrontendImplementation.accepted
    rw [readReplyRel_congr codec _ v v' hv]

theorem handle_valid_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node)
    (inputb : Runtime.Input Buffer FrontendAPI.Context LazySignature)
    (ctx : FrontendAPI.Context) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time) :
    ProofBuilder.ProgramHandleValidAt FrontendImplementation.program
      FrontendImplementation.interface crypto codec Eq Eq node inputb ctx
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
  have hv : ∀ a b c, (codec.dec b).isSome = true →
      dir.verifier (EnumeratedNetwork.verifyKey crypto honest signed) a b c () =
        dir.verifier (EnumeratedNetwork.verifyKey crypto honest
          (ProofBuilder.signedFilter codec signed)) a b c () :=
    fun a b c hb => EnumeratedNetwork.atNodes_verify_congr crypto honest _ _ _ a b c
      (fun src => verify_filter crypto codec honest signed src b c hb)
  rcases inputb with ⟨sys0, env, ictx, evt⟩
  have key := handle_valid_ids codec node (idOf dir sys) hns vf
    (fun a b c hb => hv a b c hb) ictx evt
  obtain ⟨k2, k3⟩ := key
  have L : ∀ (s : NodeRuntime.Procedures Buffer LazySignature)
      (e : Buffer) (c : FrontendAPI.Context), s.transmit = sys.transmit →
      FrontendImplementation.handleHelper codec node
          { sys := s, env := e, ctx := c, evt := evt } =
        Prod.map id (fun x => e ∪ lift dir x)
          (FrontendImplementation.handleHelper codec node
            { sys := idOf dir s, env := ∅, ctx := c, evt := evt }) :=
    fun s e c hs => handleHelper_lift codec node dir s e c evt (hT s hs)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show FrontendImplementation.handleHelper codec node
        { sys := sys, env := env, ctx := ictx, evt := evt } =
      ((FrontendImplementation.handleHelper codec node
        { sys := sys, env := ∅, ctx := ictx, evt := evt }).1,
        env ∪ (FrontendImplementation.handleHelper codec node
        { sys := sys, env := ∅, ctx := ictx, evt := evt }).2)
    rw [L sys env ictx rfl, L sys ∅ ictx rfl]
    simp only [Finset.empty_union]
    rfl
  · show ProofBuilder.TransmissionEncodingValidBuffer codec
      (FrontendImplementation.handleHelper codec node
        { sys := sys, env := ∅, ctx := ictx, evt := evt }).2
    rw [L sys ∅ ictx rfl]
    simpa using lift_valid codec dir _ k2
  · show FrontendImplementation.handleHelper codec node
        { sys := sys, env := env, ctx := ictx, evt := evt } =
      FrontendImplementation.handleHelper codec node
        { sys := { sys with verify := vf }, env := env, ctx := ictx,
          evt := evt }
    rw [L sys env ictx rfl, L { sys with verify := vf } env ictx rfl]
    exact congrArg _ k3
  · intro hc
    subst hc
    rfl
  · show FrontendImplementation.interfaceHelper codec node _ =
      FrontendImplementation.interfaceHelper codec node _
    exact interfaceHelper_ext codec node _ evt _ _ _ hv

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message) :
    ProofBuilder.ProgramHandleValid FrontendImplementation.program
      FrontendImplementation.interface crypto codec Eq Eq := by
  intro node inputb ctx honest signed time
  exact handle_valid_at crypto codec node inputb ctx honest signed time

end FrontendRemoveNetwork
