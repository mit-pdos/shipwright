import Lib4.ReplicatedLogService.Spec
import Framework.HonestNodeProof
import Lib4.ReplicationService.Refinement
import Framework.HonestNodeProof
import Framework.Linkaux.OkFrom

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicationServiceRestriction

theorem frontendMessage_msg {LM : Type} (codec : Codec.Bytes (MessageL LM))
    (msg : Runtime.Message) (sigs : List Signature) :
    RSMImplementation.frontendMessage codec (.message msg sigs) = true ↔
      IsFEMsg codec msg := by
  simp only [RSMImplementation.frontendMessage, IsFEMsg]
  rcases codec.dec msg with _ | (_ | (_ | _)) <;> simp

theorem notifications_eq {Private Nonce : Type}
    {T : ReplicationServiceAPI.ServiceType}
    (pcall : AbstractReplicationService.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (ast : AbstractReplicationService.State Private T)
    (id : NodeID) (k : Runtime.PublicKey)
    (hk : crypto.members.key? id = some k)
    (msg : Runtime.Message) (sigs : List Signature)
    (anode : AbstractReplicationService.Node T) (rs : List T.Result)
    (hd : pcall.notify ast.extra.priv k msg sigs = rs.length)
    (hb : anode.notified + rs.length ≤ anode.issued.length ∧
      id < ast.extra.lmach.done.length ∧
      anode.notified + rs.length ≤ (ast.extra.lmach.done[id]!).length)
    (hs : Dafny.Seq.slice (ast.extra.lmach.done[id]!) anode.notified
      (anode.notified + rs.length) = rs) :
    AbstractReplicationService.notifications pcall crypto ast id
      (.message msg sigs) anode = rs := by
  have hb' : AbstractReplicationService.Deliverable crypto ast k anode
      (AbstractReplicationService.notifiedAfter pcall ast k msg
          sigs anode) := by
    rw [AbstractReplicationService.notifiedAfter, hd]
    exact ⟨hb.1, id, Runtime.Members.rank?_key? hk, hb.2⟩
  simp only [AbstractReplicationService.notifications, hk, ite_eq_left hb']
  rw [AbstractReplicationService.notifiedAfter, hd, hs]

theorem aState_node_get {LM P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (id : Nat)
    (h : (aState A codec st).nodes[id]!.isSome = true) :
    ∃ h' : id < st.nodes.length ∧ st.nodes[id]!.isSome = true,
      (aState A codec st).nodes[id]!.get h =
        interpretNodeAt A.opcodec codec st id (st.nodes[id]!.get h'.2) := by
  obtain ⟨hl, hg⟩ := aState_nodes A codec st
  have a := h
  rw [hg, Option.isSome_map] at a
  have b : id < st.nodes.length := by
    by_contra hb
    rw [getElem!_neg st.nodes id hb] at a
    cases a
  refine ⟨⟨b, a⟩, ?_⟩
  simp only [hg, Option.get_map]

theorem notifications_zero {Private Nonce : Type}
    {T : ReplicationServiceAPI.ServiceType}
    (pcall : AbstractReplicationService.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (ast : AbstractReplicationService.State Private T)
    (id : NodeID) (k : Runtime.PublicKey)
    (hk : crypto.members.key? id = some k) (msg : Runtime.Message)
    (sigs : List Signature) (anode : AbstractReplicationService.Node T)
    (hd : pcall.notify ast.extra.priv k msg sigs = 0) :
    AbstractReplicationService.notifications pcall crypto ast id
      (.message msg sigs) anode = [] := by
  simp [AbstractReplicationService.notifications,
    AbstractReplicationService.notifiedAfter, hk, hd, Dafny.Seq.slice]

theorem notify_at {LM P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature)
    (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    notifyAt A pcall0 codec (interpretPrivate st) id msg sigs =
      if IsFEMsg codec msg then
        (FrontendAPI.collect (repsOf st) id
          (st.nodes[id]!.get h.2).first.notified
          (st.nodes[id]!.get h.2).first.submitted
          (st.nodes[id]!.get h.2).first.replies
          ((fepCall pcall0 codec).reply st.extra.first.priv msg sigs)).2.2.length
      else 0 := by
  unfold notifyAt interpretPrivate
  by_cases hm : IsFEMsg codec msg
  · rw [dite_eq_left ⟨h.1, h.2, hm⟩, ite_eq_left hm]
    rfl
  · rw [dite_eq_right (fun hc => hm hc.2.2), ite_eq_right hm]

theorem filterMap_dec_enc {α : Type} [DecidableEq α]
    (codec : Codec.Bytes α) (h : Codec.Invertible codec) (l : List α) :
    (l.map codec.enc).filterMap codec.dec = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : codec.dec (codec.enc x) = some x := by
      have := h x
      simpa [Codec.invertibleFor] using this
    simp [hx, ih]

theorem key_of_node {P1 P3 P5 Machine Result Nonce : Type}
    (crypto : Cryptosystem Nonce) (st : State P1 P3 P5 Machine Result)
    (hdir : nDir st = crypto.members)
    (hsz : crypto.members.size = st.nodes.length) (id : NodeID)
    (h : id < st.nodes.length) :
    ∃ k, crypto.members.key? id = some k ∧ (nDir st).rank? k = some id := by
  have hi : id < crypto.members.ranked.length := by
    rw [Runtime.Members.length_ranked, hsz]; exact h
  refine ⟨_, List.getElem?_eq_getElem hi, ?_⟩
  rw [hdir]
  exact crypto.members.rank?_getElem id hi

theorem notify_key {LM P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (k : Runtime.PublicKey) (id : NodeID)
    (h : (nDir st).rank? k = some id)
    (msg : Runtime.Message) (sigs : List Signature) :
    notify A pcall0 codec (interpretPrivate st) k msg sigs =
      notifyAt A pcall0 codec (interpretPrivate st) id msg sigs := by
  unfold notify
  rw [show (interpretPrivate st).1.second.dir = nDir st from rfl, h]

theorem accept_bounds {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) (qy : Query A.Result)
    (h1 : InvarHelper A st)
    (h2 : RepliedIsLog A st) (h3 : NotifiedLe A st) (hs : HonestSuper st)
    (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st))
    (h4 : ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
      codec pcall0) st id (.message msg sigs) qy)
    (h5 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let fn := (st.nodes[id]!.get h5.2).first
    let kk := (FrontendAPI.collect (repsOf st) id fn.notified
      fn.submitted fn.replies
      ((fepCall pcall0 codec).reply st.extra.first.priv msg sigs)).2.2.length
    fn.notified + kk ≤ fn.issued.length ∧
    fn.notified + kk ≤
      (st.extra.second.a.first.done[id]!).length := by
  intro fn kk
  obtain ⟨-, -, -, -, -, -, -, hRA, hRS⟩ :=
    query_parts_fe A pcall0 crypto codec st id _ qy h4 h5
  obtain ⟨hk1, -⟩ := accepted_slice A st id fn
    ((fepCall pcall0 codec).reply st.extra.first.priv msg sigs) h2 hs hsub hRS
    (fun h i c r hrd hh' => hRA msg sigs h i c r hrd hh')
  have hob := (h1.2.1.2 id h5).1
  have hle : fn.notified + kk ≤
      (st.extra.second.a.first.done[id]!).length := by
    rcases Nat.eq_zero_or_pos kk with h0 | h0
    · rw [h0, Nat.add_zero]; exact h3 id h5
    · exact hk1 h0
  exact ⟨le_trans hle hob, hle⟩

theorem query_condition_at {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) [DecidableEq A.Machine]
    [DecidableEq A.Result] (pcall0 : PrePrivateCall LM P1 P5)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine)))
    (st : State P1 P3 P5 A.Machine A.Result) (id : NodeID)
    (evt : Event) (qy : Query A.Result)
    (h : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    let vx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    let avx := aVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec
      (Invar A pcall0 aparams) (vx.Qyp crypto codec pcall0)
        (avx.Qyp crypto codec (interpretPrivateCall A pcall0))
      (interpretExtra A) (interpretNode A.opcodec)
      (RSMImplementation.interface A.rcodec) st id evt qy := by
  intro vx avx
  rintro ⟨⟨hinv, -, -, hsz, hz, hRL, hNL, -, -, -, hsup, -⟩, hq⟩
  have hinv' := hinv
  obtain ⟨hauth, hdone, hnok⟩ := hinv
  simp only [avx, aVx, AbstractReplicationService.spec,
    AbstractReplicationService.QueryValid]
  rw [ifHonest_eq_dite]
  split
  next hh =>
    obtain ⟨h', e⟩ := aState_node_get A codec st id hh.2
    have e' : (ProofBuilder.semiInterpretStateExtra codec
        (interpretExtra A) (interpretNode A.opcodec) st).nodes[id]!.get
          hh.2 = interpretNodeAt A.opcodec codec st id
            (st.nodes[id]!.get h'.2) := e
    rw [e']
    have hqf := query_parts_fe A pcall0 crypto codec st id evt qy hq h'
    have hdec := hnok.1 id h'
    obtain ⟨d1, d2, -⟩ := decodeAll_ok A.opcodec _ hdec
    obtain ⟨k, hk, hik⟩ := key_of_node crypto st hz.2.1 hsz id h'.1
    refine ⟨?_, ?_⟩
    · simp only [RSMImplementation.interface]
      rw [hqf.1, interpretIssued A.opcodec codec st id _ d1, d2 d1]
    · change (RSMImplementation.interface A.rcodec codec evt qy).notifications () =
        AbstractReplicationService.notifications
          (interpretPrivateCall A pcall0 codec) crypto
          (aState A codec st) id evt
          (interpretNodeAt A.opcodec codec st id (st.nodes[id]!.get h'.2))
      simp only [RSMImplementation.interface, RSMImplementation.notifications]
      cases evt with
      | message msg sigs =>
        have hn := (notify_key A pcall0 codec st k id hik msg sigs).trans
          (notify_at A pcall0 codec st id msg sigs h')
        by_cases hm : IsFEMsg codec msg
        · have hr :
              RSMImplementation.frontendMessage codec (.message msg sigs) = true :=
            (frontendMessage_msg codec msg sigs).mpr hm
          rw [ite_of_pos hr]
          rw [ite_of_pos hm] at hn
          obtain ⟨-, -, -, -, -, -, hAV, hRA, hRS⟩ := hqf
          have hacc : qy.first.accepted () =
              (FrontendAPI.collect (repsOf st) id
                (st.nodes[id]!.get h'.2).first.notified
                (st.nodes[id]!.get h'.2).first.submitted
                (st.nodes[id]!.get h'.2).first.replies
                ((fepCall pcall0 codec).reply st.extra.first.priv msg sigs)).2.2 := by
            have e := hAV
            unfold AbstractFrontend.AcceptedValid at e
            exact e
          rw [hacc]
          obtain ⟨hk1, hk2⟩ := accepted_slice A st id (st.nodes[id]!.get h'.2).first
            ((fepCall pcall0 codec).reply st.extra.first.priv msg sigs) hRL hsup hz.1 hRS
            (fun h i c r hrd hh' => hRA msg sigs h i c r hrd hh')
          rw [hk2, filterMap_dec_enc A.rcodec h.2]
          generalize hkk : (FrontendAPI.collect (repsOf st) id
                (st.nodes[id]!.get h'.2).first.notified
                (st.nodes[id]!.get h'.2).first.submitted
                (st.nodes[id]!.get h'.2).first.replies
                ((fepCall pcall0 codec).reply st.extra.first.priv msg
                  sigs)).2.2.length = kk at hk1 hk2 hn
          have hob := (hdone.2 id h').1
          have hle : (st.nodes[id]!.get h'.2).first.notified + kk ≤
              (st.extra.second.a.first.done[id]!).length := by
            rcases Nat.eq_zero_or_pos kk with h0 | h0
            · rw [h0, Nat.add_zero]; exact hNL id h'
            · exact hk1 h0
          have hslen : (Dafny.Seq.slice (st.extra.second.a.first.done[id]!)
              (st.nodes[id]!.get h'.2).first.notified
              ((st.nodes[id]!.get h'.2).first.notified + kk)).length = kk := by
            rw [Dafny.Seq.length_slice _ _ _ hle (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
          have hb : (interpretNodeAt A.opcodec codec st id
              (st.nodes[id]!.get h'.2)).notified + kk ≤
              (interpretNodeAt A.opcodec codec st id
                  (st.nodes[id]!.get h'.2)).issued.length := by
            rw [interpretIssued A.opcodec codec st id _ d1, d2 d1]
            exact le_trans hle hob
          have hid : id < (aState A codec st).extra.lmach.done.length := by
            show id < st.extra.second.a.first.done.length
            rw [hdone.1]; exact h'.1
          exact (notifications_eq _ _ _ id k hk msg sigs _ _
            (hn.trans hslen.symm) ⟨by rw [hslen]; exact hb, hid,
              by rw [hslen]; exact hle⟩ (by rw [hslen]; rfl)).symm
        · have hr : RSMImplementation.frontendMessage codec (.message msg sigs) =
              false := by
            cases h : RSMImplementation.frontendMessage codec (.message msg sigs)
            · rfl
            · exact absurd ((frontendMessage_msg codec msg sigs).mp h) hm
          rw [ite_of_neg (by simp [hr])]
          rw [ite_of_neg hm] at hn
          exact (notifications_zero _ _ _ id k hk msg sigs _ hn).symm
      | interrupt =>
         simp [RSMImplementation.frontendMessage,
          AbstractReplicationService.notifications]
      | timeout t =>
         simp [RSMImplementation.frontendMessage,
          AbstractReplicationService.notifications]
  · trivial

theorem zShape_step {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (hz : ZShape crypto st) :
    ZShape crypto (nextState A pcall0 cparams crypto codec st tr qy) := by
  have hd := nextState_zdirs A pcall0 cparams crypto codec st tr qy
  have hn := hd.2.2.1
  have hr := hd.2.2.2.1
  obtain ⟨h1, h2, h3⟩ := hz
  exact ⟨by rw [hn, hr]; exact h1, by rw [hn]; exact h2,
    seated_next A pcall0 cparams crypto codec st tr qy h3⟩

theorem invar_step {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st tr.base qy)
    (h3 : InvarHelper A st)
    (h4 : Codec.Invertible A.opcodec)
    (hva : VouchedAuthentic st) (hI : ∀ {i : Nat}, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      SizesFit st) (hz : ZShape crypto st) :
    let st' := nextState A pcall0 cparams crypto codec st tr qy
    InvarHelper A st' ∧
    (∀ cv ∈ st'.extra.second.a.first.logReqs, AuthenticCV st cv) ∧
    interpretParams st' = interpretParams st ∧ VouchedAuthentic st' := by
  by_cases hh : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
                             st.nodes[dest]!.isSome = true
      | .global _ => False)
  · obtain ⟨a, b, -, d, -, e⟩ :=
      invar_local A pcall0 cparams crypto codec st tr qy hh h2 h3 h4 hva
          (by rcases tr with ⟨⟨g⟩ | ⟨d, c, l⟩, a⟩ <;> [exact hh.elim; exact hI hh]) hz
    exact ⟨a, b, d, e⟩
  · obtain ⟨a, b, -, d, -, e⟩ :=
      invar_byzantine A pcall0 cparams crypto codec st tr qy hh h3 hva hz.1
    exact ⟨a, b, d, e⟩

theorem transition_condition_at {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (pcall0 : PrePrivateCall LM P1 P5) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM))
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine)))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h1 : Codec.Invertible A.opcodec) :
    let cparams := ProofBuilder.mapParams RSMImplementation.pp aparams
    let vx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    let avx := aVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx.ctx0
      (RSMImplementation.context A.opcodec) (Invar A pcall0 aparams)
      (interpretExtra A) (interpretNode A.opcodec)
      (interpretTransition A pcall0 cparams) (vx.extra' crypto codec pcall0)
      (avx.extra' crypto codec (interpretPrivateCall A pcall0))
        (vx.node' crypto codec pcall0) vx.Tickp
        (vx.Qyp crypto codec pcall0) (fun _ _ => True)
      st tr qy := by
  intro cparams vx avx
  rintro ⟨⟨hinv, hfit, hdir, hsz, hz, hrl, hnl, hro, hvc, hva, hsup, hlive⟩, hqv, -⟩
  have hI : ∀ {i : Nat}, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      SizesFit st := fun hh =>
    lsIssuers_of_fit hfit (honestNode_of_guard hh)
  have hnx : ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
      (vx.node' crypto codec pcall0) st
      { base := ProofBuilder.restrictTransition
          (RSMImplementation.context A.opcodec) crypto
          codec vx.ctx0 qy tr.base, abs := tr.abs } =
      nextState A pcall0 cparams crypto codec st tr qy := rfl
  obtain ⟨hinv', hauth', hip, hva'⟩ :=
    invar_step A pcall0 cparams crypto codec st tr qy hqv hinv h1 hva hI hz
  simp only [hnx]
  have hsp := (nextState_params A pcall0 cparams crypto codec st tr qy).2.1
  have hlen0 : (nextState A pcall0 cparams crypto codec st tr qy).nodes.length =
      st.nodes.length := by
    rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
    · rw [(child_step_global A pcall0 cparams crypto codec st _ qy trivial).1]
    · simp [nextState, ProofBuilder.next, rTr, ProofBuilder.restrictTransition,
        ProofBuilder.nextNodes]
  refine ⟨⟨hinv', paramsFit_nextState A pcall0 cparams
    crypto codec aparams st tr qy hfit, by rw [hsp]; exact hdir,
    by rw [hlen0]; exact hsz,
    zShape_step A pcall0 cparams crypto codec st tr qy hz,
    repliedIsLog_step A pcall0 cparams crypto codec st tr qy hqv hinv h1 hrl
      hva hI hz,
    notifiedLe_step A pcall0 cparams crypto codec st tr qy hqv hinv h1 hrl
      hnl hva hsup hI hz,
    resultsOk_step A pcall0 cparams crypto codec st tr qy hqv hinv hro hva
      hsup hI hz,
    vouchedChecks_step A pcall0 cparams crypto codec st tr qy hqv hva hvc hz, hva',
    honestSuper_step A pcall0 cparams crypto codec st tr qy hsup,
    liveOk_step A pcall0 cparams crypto codec st tr qy hqv hinv hva hvc hlive hI
      hz⟩,
    ?_⟩
  have hSF : SizesFit st := by
    obtain ⟨h0, hh0⟩ := honest_exists st hsup
    exact hI (honestAt_toF st h0 hh0)
  have hip' := hip
  simp only [avx, aVx, AbstractReplicationService.spec,
    AbstractReplicationService.nextBase]
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  ·
    obtain ⟨hn, hl, -⟩ := child_step_global A pcall0 cparams crypto codec st
      ⟨.global g, abs⟩ qy trivial
    simp only [Prod.mk.injEq] at hl
    obtain ⟨hm, hd, -⟩ := hl
    simp only [interpretExtra, interpretExtraAt, ProofBuilder.semiInterpretStateExtra,
      AbstractReplica.LogState.logged, hm, hd, hip]
    rfl
  · simp only
    set st' := nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy
      with hst'
    set ptr := pTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy
      with hptr
    have hstk := (child_step_local A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy trivial hz.1).2.2.2.1
    simp only at hstk
    have hlm : interpretExtraAt A codec st' = { interpretExtraAt A codec st with
        priv := interpretPrivate st',
        lmach := AbstractReplica.LogState.logged (T := A.toServiceType)
          st'.extra.second.a.first } := by
      simp only [interpretExtraAt, hip]
    have hit : interpretTransition A pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy =
        { priv := interpretPrivate st',
          ops := if (match ptr.base with | .local_ _ _ _ => True | .global _ => False) ∧
              ∀ cv ∈ ptr.abs.first.ops, cv ∈ st'.extra.second.a.first.logReqs then
            cvsOps A st.extra.second.a.second.params.dir.dir st.nodes.length
              (AbstractReplica.LogState.logged (T := A.toServiceType) st.extra.second.a.first)
              ptr.abs.first.ops
          else [] } := rfl
    show (ProofBuilder.semiInterpretStateExtra codec (interpretExtra A)
        (interpretNode A.opcodec) st').extra = _
    simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra]
    rw [hlm, hit]
    by_cases hC : (match ptr.base with | .local_ _ _ _ => True | .global _ => False) ∧
        ∀ cv ∈ ptr.abs.first.ops, cv ∈ st'.extra.second.a.first.logReqs
    ·
      obtain ⟨i, hv⟩ : ∃ i, toM st dest = some i := by
        rcases hv : toM st dest with _ | i
        · have := pTr_nonmember A pcall0 cparams crypto codec st dest ctx l abs qy hv
          rw [hptr, this] at hC
          exact hC.1.elim
        · exact ⟨i, rfl⟩
      have hx := (hstk.1 i hv).1
      have hlog : AbstractReplica.LogState.logged (T := A.toServiceType)
          st'.extra.second.a.first =
          ptr.abs.first.ops.foldl (ReplicaAPI.applyCV A st.extra.second.a.second.params.dir.dir
            st.extra.second.a.first.params.issuers)
            (AbstractReplica.LogState.logged (T := A.toServiceType)
              st.extra.second.a.first) := by
        have e := AbstractReplica.nextExtra_logged A
          (AbstractProtocol2OptionalBroadcast.codec2 codec) (sSt st) ptr
        rw [← hx] at e
        exact e.trans (ite_of_pos hC _ _)
      rw [ite_of_pos hC]
      have hb := execAll_cvs A crypto (aState A codec st)
        (by rw [(aState_nodes A codec st).1, hsz]) []
        ptr.abs.first.ops
        (AbstractReplica.LogState.logged (T := A.toServiceType) st.extra.second.a.first)
        (honest_cvs_from_authentic A codec st _
          hinv.2.2 (fun cv hcv => hauth' cv (hC.2 cv hcv)))
      obtain ⟨hal, -⟩ := aState_nodes A codec st
      simp only [hal, List.append_nil] at hb
      rw [← hdir] at hb
      generalize he : AbstractReplicationService.execAll _ _ _ _ _ = r
      have hr := he.symm.trans hb
      rw [hr]
      simp only
      rw [hlog, show st.extra.second.a.first.params.issuers = st.nodes.length from hSF.1]
      rfl
    ·
      rw [ite_of_neg hC]
      have hlog : AbstractReplica.LogState.logged (T := A.toServiceType)
          st'.extra.second.a.first =
          AbstractReplica.LogState.logged (T := A.toServiceType)
            st.extra.second.a.first := by
        rcases hv : toM st dest with _ | i
        · obtain ⟨hse, -⟩ := hstk.2 hv
          show AbstractReplica.LogState.logged (T := A.toServiceType) (sSt st').extra.first = _
          rw [hse]; rfl
        · have hx := (hstk.1 i hv).1
          have e := AbstractReplica.nextExtra_logged A
            (AbstractProtocol2OptionalBroadcast.codec2 codec) (sSt st) ptr
          rw [← hx] at e
          exact e.trans (ite_of_neg hC _ _)
      simp only [AbstractReplicationService.execAll]
      rw [hlog]
      rfl

theorem transition_node_condition_at {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (pcall0 : PrePrivateCall LM P1 P5) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM))
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine)))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (id : NodeID) (h1 : Codec.Invertible A.opcodec) :
    let cparams := ProofBuilder.mapParams RSMImplementation.pp aparams
    let vx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    let avx := aVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0
      (RSMImplementation.context A.opcodec) (Invar A pcall0 aparams)
      (interpretExtra A) (interpretNode A.opcodec)
      (interpretTransition A pcall0 cparams) (vx.extra' crypto codec pcall0)
      (avx.extra' crypto codec (interpretPrivateCall A pcall0))
        (vx.node' crypto codec pcall0)
        (avx.node' crypto codec (interpretPrivateCall A pcall0)) vx.Tickp
        (vx.Qyp crypto codec pcall0) (fun _ _ => True)
      st tr qy id := by
  intro cparams vx avx hh
  obtain ⟨⟨hinv, -, hdir, hsz, hz, hrl, hnl, -, -, hva, hsup, -⟩, hqv, hid, hs, -⟩ := hh
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · rfl
  simp only
  have hnode' : (vx.node' crypto codec pcall0) st
      (⟨ProofBuilder.restrictTransition (RSMImplementation.context A.opcodec)
        crypto codec vx.ctx0 qy (.local_ dest ctx l), abs⟩ :
          AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P3 P5))
      id (st.nodes[id]!.get hs) =
      { first := AbstractFrontend.nextNode (fepCall pcall0 codec) crypto
              (fSt st) (fTr A pcall0 cparams crypto codec st
                ⟨.local_ dest ctx l, abs⟩ qy) id (st.nodes[id]!.get hs).first,
        second := ((vx.node' crypto codec pcall0) st
          (⟨ProofBuilder.restrictTransition (RSMImplementation.context A.opcodec)
            crypto codec vx.ctx0 qy (.local_ dest ctx l), abs⟩ :
              AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P3 P5))
          id (st.nodes[id]!.get hs)).second } := rfl
  rw [hnode']
  simp only [interpretNode, avx, aVx, AbstractReplicationService.spec,
    AbstractReplicationService.nextNode]
  by_cases hd : dest = id
  · subst hd
    have hdn : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true :=
        ⟨hid, hs⟩
    obtain ⟨-, -, -, -, -, -, hsome, -, -, -, hstep⟩ :=
      ls_local A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy hdn hqv hva hz
    obtain ⟨-, hnodef⟩ := child_step_local_fe A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy trivial
    have h' : (nextState A pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy).nodes[dest]!.isSome = true := by
      rw [hsome dest hid]; exact hs
    obtain ⟨hiss, -⟩ := hstep hdn h'
    have hns := (notified_step A pcall0 cparams crypto codec st dest ctx l abs qy
      hdn hqv hva hz h').1
    rw [← hnodef dest hdn h']
    simp only [not_true_eq_false, ↓reduceIte]
    generalize (nextState A pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy).nodes[dest]!.get h' = node' at hiss hns ⊢
    have hdec := hinv.2.2.1 dest hdn
    obtain ⟨d1, -, -⟩ := decodeAll_ok A.opcodec _ hdec
    have hanode :
        interpretNodeAt A.opcodec codec st dest (st.nodes[dest]!.get hs) =
        { issued :=
            (decodeAll A.opcodec (st.nodes[dest]!.get hs).first.issued).get d1,
          notified := (st.nodes[dest]!.get hs).first.notified } := by
      rw [← interpretIssued A.opcodec codec st dest _ d1]
      rfl
    have hlhs : ∀ (S : State P1 P3 P5 A.Machine A.Result) x,
        interpretNodeAt A.opcodec codec S dest ⟨node'.first, x⟩ =
        { issued := (decodeAll A.opcodec node'.first.issued).getD [],
          notified := node'.first.notified } := by
      intro S x
      simp only [interpretNodeAt]
      cases decodeAll A.opcodec node'.first.issued <;> rfl
    rw [hlhs, hanode, hns]
    cases l with
    | timeout t =>
      simp only [EnumeratedNetwork.transitionEvent, Nat.add_zero] at hiss ⊢
      simp only [hiss]
      rw [option_get_d _ _ d1]
    | interrupt =>
      simp only [EnumeratedNetwork.transitionEvent, Nat.add_zero] at hiss ⊢
      cases hi : ctx.issue () with
      | none =>
        simp only [hi] at hiss
        simp only [hiss]
        rw [option_get_d _ _ d1]
      | some op =>
        simp only [hi] at hiss
        have hinv : A.opcodec.dec (A.opcodec.enc op) = some op := by
          have := h1 op
          simpa [Codec.invertibleFor] using this
        obtain ⟨-, -, hap⟩ := decodeAll_append A.opcodec _ op hdec hinv
        simp only [hiss, hap d1, Option.getD_some]
    | message created src msg presigs =>
      obtain ⟨k, hk, hik⟩ := key_of_node crypto st hz.2.1 hsz dest hid
      simp only [EnumeratedNetwork.transitionEvent] at hiss ⊢
      simp only [hk]
      delta AbstractReplicationService.notifiedAfter
      simp only [hiss]
      rw [option_get_d _ _ d1]
      have hN := (notify_key A pcall0 codec st k dest hik msg
        (EnumeratedNetwork.signMessages crypto presigs src)).trans
        (notify_at A pcall0 codec st dest msg
          (EnumeratedNetwork.signMessages crypto presigs src) hdn)
      change (interpretPrivateCall A pcall0 codec).notify
          (interpretPrivate st) k msg
            (EnumeratedNetwork.signMessages crypto presigs src) = _ at hN
      have hN' : (interpretPrivateCall A pcall0 codec).notify
          (ProofBuilder.semiInterpretStateExtra codec
            (interpretExtra A) (interpretNode A.opcodec) st).extra.priv
          k msg (EnumeratedNetwork.signMessages crypto presigs src) = _ := hN
      rw [hN']
      obtain ⟨-, hlen', -⟩ := decodeAll_ok A.opcodec _ hdec
      by_cases hm : IsFEMsg codec msg
      · simp only [ite_of_pos hm]
        have hq : qy.isSome = true := hqv.1.mp hdn
        obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
        obtain ⟨r1, r2⟩ := accept_bounds A pcall0 crypto codec st dest msg
          (EnumeratedNetwork.signMessages crypto presigs src) q
          hinv hrl hnl hsup hz.1 (hqv.2 q rfl) hdn
        rw [ite_of_pos ⟨by rw [hlen' d1]; exact r1, dest,
          Runtime.Members.rank?_key? hk, by
            show dest < st.extra.second.a.first.done.length
            rw [hinv.2.1.1]; exact hid, r2⟩]
      · simp only [ite_of_neg hm, Nat.add_zero]
        split <;> rfl
  · obtain ⟨c1, l1, hb1⟩ :=
      child_dest A pcall0 cparams crypto codec st dest ctx l abs qy
    simp only [hd, not_false_eq_true, ↓reduceIte]
    simp only [AbstractFrontend.nextNode, hb1, Ne.symm hd, ↓reduceIte]
    rfl

theorem context_condition {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM))
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine))) :
    let cparams := ProofBuilder.mapParams RSMImplementation.pp aparams
    let vx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    ProofBuilder.TransparentSemiReducedConditionsContext crypto codec vx.ctx0
      (RSMImplementation.context A.opcodec) (Invar A pcall0 aparams)
      (interpretExtra A) (interpretNode A.opcodec)
      (interpretTransition A pcall0 cparams) (vx.Qyp crypto codec pcall0)
      (ProofBuilder.ContextStepAt (childContextStep A) crypto codec pcall0)
      (ProofBuilder.ContextStepAt
        (none : (AbstractReplicationService.sig
          (PrivParams := RSMImplementation.PrivateParameters)
          (Codec.Bytes (MessageL LM) → AbstractReplicationService.PrivateCall
            (Private P1 P3 P5 A.Machine A.Result))
          (Private P1 P3 P5 A.Machine A.Result) A.toServiceType
            (MessageL LM)).ContextStep Nonce)
        crypto codec (interpretPrivateCall A pcall0)) := by
  intro cparams vx
  rintro st tr qy ⟨hinv, hqv, -⟩
  exact ⟨trivial, (AbstractReplica.logContextStep_iff _ _ _).2
    (ls_context_step A pcall0 cparams crypto codec st tr qy hqv
      hinv.2.2.2.2.2.2.2.2.1 hinv.2.2.2.2.1.2.2),
    (AbstractReplica.reqsContextOf_iff (AbstractProtocol2Sum.codec2 codec) _ _ _).2
    (reqs_context_step A pcall0 cparams crypto codec st tr qy hqv
      hinv.2.2.2.2.2.2.2.2.1 hinv.2.2.2.2.1.2.2)⟩

theorem less5_iff (x y : Pfx) : Orders.NatThenN 4 Orders.Nat_ x y ↔
    (x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧
      (x.2.2.1 < y.2.2.1 ∨ (x.2.2.1 = y.2.2.1 ∧ (x.2.2.2.1 < y.2.2.2.1 ∨
        (x.2.2.2.1 = y.2.2.2.1 ∧ x.2.2.2.2 < y.2.2.2.2)))))))) :=
  Iff.rfl

section MeasureEqs
variable {LM P1 P3 P5 Machine Result Nonce : Type} (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (MessageL LM)) (k : Runtime.PublicKey) (cnt : Counter)
  (S : State P1 P3 P5 Machine Result) (src : NodeID)
  (hk : crypto.members.rank? k = some src) (c : Nat)
  (hc : (feN S src).notified = c)
include hk hc

theorem m_D (hD : (dissSet S src c).Nonempty) :
    measureAt crypto codec ⟨k, cnt⟩ S =
      ((cnt + 1 - c, aSum S src c, 2,
        (dissSet S src c).card, 0),
        .extraF (.view (AbstractFrontend.Task.requestF src c
          (toF S (leastOf (dissSet S src c)))))) := by
  subst hc
  simp only [measureAt, hk]
  simp only [hD, ↓reduceIte]

theorem m_A (hD : ¬ (dissSet S src c).Nonempty)
    (ha : 0 < aSum S src c) :
    measureAt crypto codec ⟨k, cnt⟩ S =
      ((cnt + 1 - c, aSum S src c, 1, 0, 0),
        .extraF (.client (AbstractReplica.Task.advanceF (advOf S src c) src))) := by
  subst hc
  simp only [measureAt, hk]
  simp only [hD, ha, ↓reduceIte]

theorem m_0 (hD : ¬ (dissSet S src c).Nonempty)
    (ha : ¬ 0 < aSum S src c) :
    measureAt crypto codec ⟨k, cnt⟩ S =
      ((cnt + 1 - c, aSum S src c, 0,
        (unheard S src c).card, yBit S src c),
        .extraF (.view (replyTask S src c))) := by
  subst hc
  simp only [measureAt, hk]
  simp only [hD, ha, ↓reduceIte]

theorem m_shape : ∃ l x y t, measureAt crypto codec ⟨k, cnt⟩ S =
    ((cnt + 1 - c, aSum S src c, l, x, y), t) := by
  subst hc
  simp only [measureAt, hk]
  split_ifs <;> exact ⟨_, _, _, _, rfl⟩

theorem m_noD (hD : ¬ (dissSet S src c).Nonempty) :
    ∃ l x y t, l ≤ 1 ∧ measureAt crypto codec ⟨k, cnt⟩ S =
    ((cnt + 1 - c, aSum S src c, l, x, y), t) := by
  subst hc
  simp only [measureAt, hk, hD, ↓reduceIte]
  split_ifs <;> exact ⟨_, _, _, _, by omega, rfl⟩

end MeasureEqs

theorem transition_task_condition_at {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (pcall0 : PrePrivateCall LM P1 P5) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM))
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine)))
    (atask : AbstractReplicationService.Task)
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (hcfg : RSMImplementation.rsConfigured aparams) :
    let cparams := ProofBuilder.mapParams RSMImplementation.pp aparams
    let vx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    let avx := aVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec vx.ctx0
      (RSMImplementation.context A.opcodec) (Invar A pcall0 aparams)
      (Orders.NatThenN 4 Orders.Nat_)
      (interpretExtra A) (interpretNode A.opcodec)
      (interpretTransition A pcall0 cparams) (measureAt crypto)
        (vx.extra' crypto codec pcall0)
      (vx.node' crypto codec pcall0) vx.Tickp (vx.Qyp crypto codec pcall0)
        (vx.Fair crypto codec pcall0)
        (avx.Fair crypto codec (interpretPrivateCall A pcall0))
        (fun _ _ => True) atask st tr qy := by
  intro cparams vx avx
  rintro ⟨⟨hinv, hfit, hdir, hsz, hz, hRL, hNL, hRO, hvc, hva, hsup, hlive⟩, hqv, -⟩
  have hnx : ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
      (vx.node' crypto codec pcall0) st
      { base := ProofBuilder.restrictTransition
          (RSMImplementation.context A.opcodec) crypto
          codec vx.ctx0 qy tr.base, abs := tr.abs } =
      nextState A pcall0 cparams crypto codec st tr qy := rfl
  simp only [hnx]
  obtain ⟨⟨hal, hW⟩, hCO, hKO, hHB⟩ := hlive
  rcases atask with ⟨k, cnt⟩
  by_cases hkn : crypto.members.rank? k = none
  · left
    intro node hnode
    obtain ⟨i, hi, -⟩ := hnode
    rw [hkn] at hi
    cases hi
  obtain ⟨src, hk⟩ := Option.ne_none_iff_exists'.mp hkn
  by_cases hP : ∃ node, HonestNode (aState A codec st).nodes src node ∧
      node.notified ≤ cnt ∧
      cnt < node.issued.length ∧
      (aState A codec st).stable = true
  swap
  · left
    intro node hnode hp
    obtain ⟨i, hi, hnode⟩ := hnode
    rw [Option.some.inj (hi.symm.trans hk)] at hnode
    exact absurd ⟨node, hnode, hp⟩ hP
  obtain ⟨node, hA, hpn, hpc, hstab⟩ := hP
  obtain ⟨h', e⟩ := aState_node_get A codec st src hA.isSome
  have hs : HonestAt st src := h'
  obtain rfl :
      node = interpretNodeAt A.opcodec codec st src (st.nodes[src]!.get h'.2) :=
    (hA.get hA.guard).symm.trans e
  have hdec := hinv.2.2.1 src h'
  obtain ⟨d1, d2, -⟩ := decodeAll_ok A.opcodec _ hdec
  have hpc' : cnt < (feN st src).issued.length := by
    rw [interpretIssued A.opcodec codec st src _ d1, d2 d1] at hpc
    rw [feN_eq st src hs]; exact hpc
  have hpn' : (feN st src).notified ≤ cnt := by rw [feN_eq st src hs]; exact hpn
  have hstab' : st.stable = true := hstab
  have hdec' : ∀ i, i < (feN st src).issued.length →
      (A.opcodec.dec (feN st src).issued[i]!).isSome = true := by
    rw [feN_eq st src hs]; exact hdec
  obtain ⟨cf1, cf2, cf3, cf4, cf5⟩ :=
    serviceConfigured_of_fit A codec aparams st src h' hfit hcfg
  have hlenA : (aState A codec st).nodes.length = st.nodes.length := (aState_nodes A codec st).1
  rw [hlenA] at cf3
  have hSH : SHonest (nextState A pcall0 cparams crypto codec st tr qy) = SHonest st :=
    sHonest_step A pcall0 cparams crypto codec st tr qy
  obtain ⟨hp1, -, -, -⟩ := nextState_params A pcall0 cparams crypto codec st tr qy
  have hzd := nextState_zdirs A pcall0 cparams crypto codec st tr qy
  have hrd' := hzd.2.2.2.1
  have hFt := hzd.2.2.2.2.2
  have hsomeS : ∀ i : Nat, ((sSt (nextState A pcall0 cparams crypto codec st tr qy)).nodes[i]!).isSome =
      ((sSt st).nodes[i]!).isSome := by
    intro i
    have e := congrFun hSH i
    by_cases hi : i < (rDir st).size
    · apply Bool.eq_iff_iff.mpr
      constructor
      · intro ha
        exact (Eq.mp e ⟨by rw [hrd']; exact hi, ha⟩ : SHonest st i).2
      · intro hb
        exact (Eq.mpr e (⟨hi, hb⟩ : SHonest st i)).2
    · rw [getElem!_neg _ i (by rw [sSt_nodes_length, hrd']; exact hi),
        getElem!_neg _ i (by rw [sSt_nodes_length]; exact hi)]
  have hset := honestSet_eq st (nextState A pcall0 cparams crypto codec st tr qy) hSH
  have hframe : ∀ x, SHonest st x → _ := fun x hx =>
    ls_step_frame A pcall0 cparams crypto codec st tr qy hqv hinv hva x hx
      (fun hh => lsIssuers_of_fit hfit (honestNode_of_guard hh)) hz
  have hmonoE : ∀ x ∈ honestSet st,
      eAt st src x ≤ eAt (nextState A pcall0 cparams crypto codec st tr qy) src x :=
    fun x hx => (hframe x ((mem_honestSet' st x).1 hx)).1 src hs.1
  have hrep := replied_sub_step A pcall0 cparams crypto codec st tr qy
  have hmono := notified_mono_step A pcall0 cparams crypto codec st tr qy hqv hinv hva hz
    src hs
  generalize hst' : nextState A pcall0 cparams crypto codec st tr qy = st'
    at hSH hp1 hrd' hFt hsomeS hset hframe hmonoE hrep hmono
  generalize hcdef : (feN st src).notified = c at hpn' hmono
  have hcst : (feN st src).notified = c := hcdef
  rcases Nat.lt_or_ge c (feN st' src).notified with hlt | hge
  · right; left
    obtain ⟨l, x, y, t, e1⟩ := m_shape crypto codec k cnt st src hk c hcst
    obtain ⟨l', x', y', t', e2⟩ := m_shape crypto codec k cnt st' src hk _ rfl
    rw [e1, e2]
    exact (less5_iff _ _).2 (Or.inl (by nat_unab; omega))
  have hceq : (feN st' src).notified = c := le_antisymm hge hmono
  obtain ⟨ha_le, ha_eq⟩ := aSum_eq st st' src c (by rw [hrd']) hsomeS hmonoE
  rcases Nat.lt_or_ge (aSum st' src c) (aSum st src c) with halt | hage
  · right; left
    obtain ⟨l, x, y, t, e1⟩ := m_shape crypto codec k cnt st src hk c hcst
    obtain ⟨l', x', y', t', e2⟩ := m_shape crypto codec k cnt st' src hk c hceq
    rw [e1, e2]
    exact (less5_iff _ _).2 (Or.inr ⟨rfl, Or.inl halt⟩)
  have haeq : aSum st' src c = aSum st src c := le_antisymm ha_le hage
  have hsame := ha_eq haeq
  obtain ⟨-, hLg⟩ := tFront_lag_same st st' src c hset hmonoE hsame
  obtain ⟨w1, w2, w3⟩ := hW src hs
  have hw2 : (feN st src).submitted ≤ c + st.extra.second.a.first.params.allotment := by
    rw [← hal, ← hcst]; exact w2
  have hsubc : c < (feN st src).submitted := by
    have hal0 : 0 < st.extra.first.params.allotment := by rw [hal]; exact cf2
    have w3' : min (feN st src).issued.length (c + st.extra.first.params.allotment) ≤
        (feN st src).submitted := by rw [← hcst]; exact w3
    have hm := Nat.lt_min.2 ⟨show c < (feN st src).issued.length by nat_unab; omega,
      show c < c + st.extra.first.params.allotment by nat_unab; omega⟩
    exact lt_of_lt_of_le hm w3'
  have hlow : (feN st src).low ≤ c := by rw [← hcst]; exact w1
  have hq0 : ∃ q ∈ honestSet st, c ≤ eAt st src q := by
    obtain ⟨q, sq, hq, hle⟩ := hRO.2.2 src h'
    refine ⟨q, (mem_honestSet' st q).2 ((sHonest_iff st q).2 ⟨sq, hq⟩), ?_⟩
    unfold eAt; rw [lsN_eq st q sq hq, ← hcst, feN_eq st src hs]; exact hle
  have hTc : c ≤ tFront st src c := by
    obtain ⟨q, hq, hle⟩ := hq0
    unfold tFront
    exact le_min (Nat.le_succ c) (le_trans hle (Finset.le_sup hq))
  have hSC : ReplicatedLogServiceAPI.ServiceConfigured
      (lSt st).extra.params.issuers (lSt st).extra.params := by
    rw [show (lSt st).extra.params.issuers = st.nodes.length from
      (lsIssuers_of_fit hfit (honestNode_of_guard hs)).1]
    exact ⟨cf1, cf2, cf3, cf4, cf5⟩
  have hDsub := dissSet_sub st st' src c hset hmonoE hsame
    (fun x hx => (hframe x ((mem_honestSet' st x).1 hx)).2) hHB
  by_cases hD : (dissSet st src c).Nonempty
  ·
    rw [m_D crypto codec k cnt st src hk c hcst hD]
    by_cases hD'n : (dissSet st' src c).Nonempty
    swap
    · right; left
      obtain ⟨l', x', y', t', hl', e2⟩ := m_noD crypto codec k cnt st' src hk c hceq hD'n
      rw [e2, haeq]
      exact (less5_iff _ _).2 (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (show l' < 2 by omega)⟩⟩)
    rw [m_D crypto codec k cnt st' src hk c hceq hD'n, haeq]
    rcases Nat.lt_or_ge (dissSet st' src c).card (dissSet st src c).card with hlt | hge
    · right; left
      exact (less5_iff _ _).2 (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hlt⟩⟩⟩)
    have hDeq : dissSet st' src c = dissSet st src c :=
      Finset.eq_of_subset_of_card_le hDsub hge
    rw [hDeq]
    right; right
    refine ⟨fun hF => ?_, rfl, by rw [hFt]⟩
    obtain ⟨hp, -⟩ := leastOf_spec _ hD
    generalize hpd : leastOf (dissSet st src c) = p at hp hF
    have hp0 := hp
    simp only [dissSet, Finset.mem_filter] at hp0
    obtain ⟨hpH, hpE, hpn, hpl⟩ := hp0
    have hpH' := (mem_honestSet' st p).1 hpH
    have hen : AbstractFrontend.RequestEnabled (fSt st)
        (fTr A pcall0 cparams crypto codec st tr qy) src c (toF st p) :=
      ⟨_, _, fe_honestN st src hs, fe_honestN st (toF st p) (honestAt_toF st p hpH'),
        hsubc, le_of_eq hcst, hlow, hstab', toF_mem_reps st hsup.2 hz.1 p hpH'⟩
    have hin := diss_admits A pcall0 cparams crypto codec st tr qy hqv hva
      (lsIssuers_of_fit hfit (honestNode_of_guard hs)) hz src p c hs hpH'
      ((fair_fe_is A pcall0 cparams crypto codec st tr qy _).1 hF) hen hpE hpn
      (fun hh2 => hpl ⟨lt_of_lt_of_le hh2.1 hTc, hh2.2⟩) hHB hw2 cf3 cf2
      (by nat_unab; omega) (hdec' c (by nat_unab; omega))
    rw [hst'] at hin
    have : p ∈ dissSet st' src c := by rw [hDeq]; exact hp
    simp only [dissSet, Finset.mem_filter] at this
    exact this.2.2.1 hin
  have hD' : ¬ (dissSet st' src c).Nonempty := fun ⟨x, hx⟩ => hD ⟨x, hDsub hx⟩
  by_cases ha : 0 < aSum st src c
  ·
    rw [m_A crypto codec k cnt st src hk c hcst hD ha,
      m_A crypto codec k cnt st' src hk c hceq hD' (by rw [haeq]; exact ha), haeq]
    have hadv : advOf st' src c = advOf st src c := by
      unfold advOf; rw [hLg, hset]
    rw [hadv]
    right; right
    refine ⟨fun hF => ?_, rfl, rfl⟩
    obtain ⟨hp, hpE, hen⟩ := advance_at st src c hD ha hq0 hSC hstab'
    generalize advOf st src c = p at hp hpE hen hF
    have hpH := (mem_honestSet' st p).1 hp
    have hmv := advance_moves A pcall0 cparams crypto codec st tr qy hqv hz p src hpH hen
      ((fair_ls_is A pcall0 cparams crypto codec st tr qy _).1 hF)
    rw [hst', hsame p hp hpE] at hmv
    exact lt_irrefl _ hmv
  have ha' : ¬ 0 < aSum st' src c := by rw [haeq]; exact ha
  have ha0 : aSum st src c = 0 := by omega
  have hall := level0_at st src c ha0
  rw [m_0 crypto codec k cnt st src hk c hcst hD ha,
    m_0 crypto codec k cnt st' src hk c hceq hD' ha', haeq]
  have hrepl : ∀ x, SHonest st x → RepliedC st (toF st x) src c := by
    intro x hx
    have hxs := (mem_honestSet' st x).2 hx
    have hcx := hall x hxs
    have hbx : eAt st src x ≤ c + st.extra.second.a.first.params.allotment :=
      le_trans (eAt_le_submitted A st src x hinv hs hx) hw2
    obtain ⟨sx, hsx⟩ := (sHonest_iff st x).1 hx
    have e := lsN_eq st x sx hsx
    unfold eAt at hcx hbx
    rw [e] at hcx hbx
    exact hRO.2.1 x sx hsx src c hs.1 hcx hbx
  have hkept : ∀ x, SHonest st x →
      ∃ r, (((feN st (toF st x)).kept.getD src Dafny.Map.empty).get? c) = some r := by
    intro x hx
    refine kept_at st src x c hKO hx hs.1 (hrepl x hx) (fun k' r' hm => ?_) ?_
    · obtain ⟨i, si, hi, hsi, -, hlt⟩ := hRO.1 (toF st x) (honestAt_toF st x hx) src k' r' hm
      have hix : i = x := ZeroExtensionRanks.toFull_inj hz.1
        (by have := hsi.lt; rwa [sSt_nodes_length] at this) hx.1 hi
      subst hix
      unfold eAt; rw [lsN_eq st i si hsi]; exact hlt
    · rw [hal]; exact le_trans (eAt_le_submitted A st src x hinv hs hx) hw2
  have hagree : ∀ h1' h2' r1 r2, SHonest st h1' → SHonest st h2' →
      (toF st h1', src, c, r1) ∈ st.extra.first.replied →
      (toF st h2', src, c, r2) ∈ st.extra.first.replied → r1 = r2 := by
    intro h1' h2' r1 r2 _ _ hm1 hm2
    obtain ⟨v1, hv1, he1⟩ := hRL _ hm1
    obtain ⟨v2, hv2, he2⟩ := hRL _ hm2
    simp only at hv1 hv2 he1 he2
    rw [hv1] at hv2
    rw [he1, he2, Option.some.inj hv2]
  have hU := unheard_ne st src c hCO hsup hz.1 hs hcst hagree
  have hrs := reply_step A pcall0 cparams crypto codec st tr qy src c hCO hstab' hs hcst
    (by rw [hst']; exact hceq) hsubc hlow hkept
    (fun i hi => toF_mem_reps st hsup.2 hz.1 i hi) hU
  rw [hst'] at hrs
  rcases hrs with hlt | ⟨heq, hylt⟩ | ⟨heq, hyeq, hteq, hnf⟩
  · right; left
    exact (less5_iff _ _).2 (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hlt⟩⟩⟩)
  · right; left
    exact (less5_iff _ _).2 (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨heq, hylt⟩⟩⟩⟩)
  · right; right
    refine ⟨fun hF => hnf ((fair_fe_is A pcall0 cparams crypto codec st tr qy _).1 hF),
      by rw [heq, hyeq], by rw [hteq]⟩

noncomputable def Traverses {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM))
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine))) :
      Prop :=
  let vx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
  let avx := aVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement (P3 := P3) (P5 := P5) A pcall0 aparams crypto)
    (RSMImplementation.context A.opcodec) (RSMImplementation.interface A.rcodec)
    (ProofBuilder.mapParams RSMImplementation.pp aparams) aparams vx pcall0 avx
      (interpretPrivateCall A pcall0) (childContextStep A) none

theorem traversal {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (pcall0 : PrePrivateCall LM P1 P5) (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (MessageL LM))
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine)))
    (h1 : Codec.Invertible A.opcodec)
    (h2 : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec)
    (hV : RSMZChild.EdgeParamsOk (crypto.directory addr) aparams)
    (hpc : pcall0.second.1 = crypto.members) :
    Traverses (P3 := P3) (P5 := P5) A pcall0 crypto codec aparams := by
  have hcfg := hV.1.1
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ :=
    side_conditions (P3 := P3) (P5 := P5) (Nonce := Nonce) A pcall0 crypto codec aparams
  refine ⟨Orders.natThenN_spec 4 _ Orders.nat_spec, hs1, hs2, hs3, hs4, hs5, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  rotate_right
  · exact context_condition A pcall0 crypto codec aparams
  · exact fun st => state_condition_at A pcall0 crypto codec aparams hV hpc st
  · exact fun st id evt qy =>
      query_condition_at A pcall0 crypto codec aparams st id evt qy h2
  · exact fun st tr qy =>
      transition_condition_at A pcall0 crypto codec aparams st tr qy h1
  · exact fun st tr qy id =>
      transition_node_condition_at A pcall0 crypto codec aparams st tr qy id h1
  · exact fun atask st tr qy =>
      transition_task_condition_at A pcall0 crypto codec aparams atask st tr qy
        hcfg

theorem proof_ok_at {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq (MessageL LM)]
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (init0 : A.Machine) (h1 : Codec.Invertible A.opcodec)
    (h2 : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec)
    (pcall : PrePrivateCall LM P1 P5) (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (MessageL LM))
    (params : List (Option (RSMImplementation.ImplParameters A.Machine)))
    (hpc : pcall.second.1 = crypto.members) :
    ProofBuilder.EdgeOkFor
      (proof (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A init0)
      pcall crypto addr codec params := by
  intro hI
  exact ⟨fun h => param_refinement params h hI.1 _ hI.2.2.2,
    traversal A pcall crypto codec params h1 h2 hI hpc⟩

theorem proof_from {LM P1 P3 P5 Nonce CN O : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq (MessageL LM)] [DecidableEq A.Operation] [DecidableEq A.Machine]
    [DecidableEq A.Result] (init0 : A.Machine) (h1 : Codec.Invertible A.opcodec)
    (h2 : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec)
    (t : ProofBuilder.Tree CN Nonce O
      (sig (PrePrivateCall LM P1 P5) P1 P3 P5 A.Machine A.Result (MessageL LM)))
    (ht : ∀ crypto, (t.priv crypto).second.1 = crypto.members) :
    ProofBuilderImplementation.EdgeFromAt RSMZChild.EdgeParamsOk
      (fun dir => ProofBuilder.TreeFrom2ParamsOk
        (FrontendImplementation.implParamsOkAt dir) (RSMZChild.ZStackOk dir))
      t (proof (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A init0) := by
  refine ⟨fun crypto addr codec params =>
      proof_ok_at A init0 h1 h2 (t.priv crypto) crypto addr codec params (ht crypto),
    fun _ _ h => h, fun dir params h => ?_⟩
  obtain ⟨hf, hz⟩ := RSMZChild.children_ok h
  refine ⟨?_, ?_⟩
  · show FrontendImplementation.implParamsOkAt dir
      (JoinNetwork2.computeParams0 (ProofBuilder.mapParams RSMImplementation.pp params))
    rw [cparams0_eq]; exact hf
  · show RSMZChild.ZStackOk dir
      (JoinNetwork2.computeParams1 (ProofBuilder.mapParams RSMImplementation.pp params))
    rw [cparams1_eq]; exact hz

end ReplicationServiceRestriction
