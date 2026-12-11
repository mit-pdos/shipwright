import Lib4H.HotStuffView.Task
import Lib4H.HotStuffRound.Proof
import Lib4H.HotStuff.HSViewChangeVoteImplementation
import Framework.Link.ParamsProof
import Framework.Linkaux.OkFrom

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffViewRestriction

noncomputable def refinement {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (aparams : List (Option HotStuffViewAPI.Parameters))
    (_crypto : Cryptosystem Nonce) : Edge P1 P2 (Message M1 M2) Nonce :=
  let cparams := ProofBuilder.mapParams HotStuffViewImplementation.pp aparams
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition pcall0 cparams,
    measure := measure_,
    Invar := Invar }

noncomputable def Traverses {M1 M2 P1 P2 Nonce : Type}
    (pcall : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2))
    (aparams : List (Option HotStuffViewAPI.Parameters)) : Prop :=
  let spec1 := @AbstractHotStuffRound.spec P1 M1 Nonce
  let spec2 := @AbstractHSViewChangeVote.spec P2 M2 Nonce
  let cparams := ProofBuilder.mapParams HotStuffViewImplementation.pp aparams
  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall aparams crypto)
    HotStuffViewImplementation.context HotStuffViewImplementation.interface
    cparams aparams (AbstractProtocol2Sum.spec spec1 spec2) pcall
    AbstractHotStuffView.spec (interpretPrivateCall pcall)
    (AbstractProtocol2Sum.contextStep spec1 spec2
      AbstractHotStuffRound.contextStep AbstractHSViewChangeVote.contextStep)
    AbstractHotStuffView.contextStep

theorem commit_send_bridge_abs {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (h : NodesInvar st) :
    AbstractHotStuffView.computeCommitSend
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      AbstractHotStuffRound.computeCommitSend
        (AbstractProtocol2Sum.nodes1 st.nodes) := by
  have hb := query_phase_send_bridge codec st
    (fun n => if n.cvote = true then n.lock.map (·.2) else none)
    (·.cvote) (by
      intro i n hi hn
      have hm := (h i ⟨hi, by rw [hn]; rfl⟩)
      simp only [hn, Option.get!_some] at hm
      obtain ⟨hr, hf, -⟩ := hm.2.2.2.2.2.1
      have e := hf hr
      simp only [interpretNodeHelper]
      simp only [e]
      rcases n.first.pccert with _ | ⟨a, b, c⟩
      · simp
      · cases c <;> simp)
  dsimp only at hb
  have hL : AbstractHotStuffView.nodesCommitSends
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      AbstractHotStuffRound.nodesCommitSends
        (AbstractProtocol2Sum.nodes1 st.nodes) := by
    refine Eq.trans ?_ hb.1
    simp only [AbstractHotStuffView.nodesCommitSends]
    congr 1; funext i
    cases (ProofBuilder.semiInterpretNodes interpretNode codec st)[i].isSome
      <;> cases (ProofBuilder.semiInterpretNodes interpretNode codec
        st)[i].get!.lock <;>
      cases (ProofBuilder.semiInterpretNodes interpretNode codec
        st)[i].get!.cvote <;> simp
  simp only [AbstractHotStuffView.computeCommitSend,
    AbstractHotStuffRound.computeCommitSend, hL, query_seqHonest_bridge]
  exact hb.2 _

theorem query_firstSome_eq (a b c : Option ViewValue) :
    AbstractHotStuffView.firstSome a b c = AbstractHotStuffRound.firstSome a b c
    := by
  cases a <;> cases b <;> rfl

theorem round_checkCertificate_secure {Pr : Type}
    (rex : AbstractHotStuffRound.ExtraState Pr) (rq : HotStuffRoundAPI.Query)
    (send pcsend csend : Option ViewValue)
    (hany : AbstractHotStuffRound.CheckAnyCertificateOk rq)
    (hp : AbstractHotStuffRound.CheckPrepareCertificateSecure rex
      rq.checkPrepareCertificate send)
    (hpc : AbstractHotStuffRound.CheckPrecommitCertificateSecure rex
      rq.checkPrecommitCertificate send pcsend)
    (hc : AbstractHotStuffRound.CheckCommitCertificateSecure rex
      rq.checkCommitCertificate send csend)
    (hok : rex.ctxok = true) (cert : ValueCertificate)
    (hs : (rq.checkCertificate cert ()).isSome = true) :
    cert.view = rex.params.view ∧ rq.checkCertificate cert () = send := by
  rw [hany cert] at hs ⊢
  simp only [AbstractHotStuffRound.firstSome] at hs ⊢
  cases h1 : rq.checkPrepareCertificate cert () with
  | some v =>
    obtain ⟨e1, e2⟩ := hp cert (by rw [h1]; rfl)
    rw [h1] at e2
    exact ⟨e1, e2 hok⟩
  | none =>
    rw [h1] at hs
    cases h2 : rq.checkPrecommitCertificate cert () with
    | some v =>
      obtain ⟨e1, e2⟩ := hpc cert (by rw [h2]; rfl)
      rw [h2] at e2
      exact ⟨e1, (e2 hok).1⟩
    | none =>
      rw [h2] at hs
      obtain ⟨e1, e2⟩ := hc cert hs
      exact ⟨e1, (e2 hok).1⟩

theorem round_nowEnterView_unseals {Pr Mr Nonce : Type}
    (rpcall : AbstractHotStuffRound.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (rcodec : Codec.Bytes Mr)
    (rst : AbstractHotStuffRound.State Pr) (id : NodeID) (evt : Event)
    (rnode : AbstractHotStuffRound.Node)
    (check : PreprepareAPI.UnsealQ → Runtime.Future →
      Option (ViewProof × ViewValue × Option ValueCertificate))
    (hR : AbstractHotStuffRound.NowEnterViewOk rpcall crypto rcodec rst id evt
      rnode check)
    (unseal_ : PreprepareAPI.UnsealQ) (stopped : Runtime.Future)
    (hs : (check unseal_ stopped).isSome = true) :
    (∃ msg sigs, evt = .message msg sigs) ∧
      (unseal_ (check unseal_ stopped).get!.1 ()).isSome = true := by
  obtain ⟨h1, h2⟩ := hR unseal_ stopped
  have hg := h2 hs
  rw [hs] at h1
  simp only [AbstractHotStuffRound.nextMessageViewProof] at h1 hg
  generalize AbstractHotStuffRound.proxy unseal_ rpcall crypto rst rnode = sp
    at h1 hg
  cases evt with
  | interrupt => simp at h1
  | timeout t => simp at h1
  | message msg sigs =>
    refine ⟨⟨msg, sigs, rfl⟩, ?_⟩
    have h1' := h1.symm
    simp only [Bool.and_true, Bool.and_eq_true] at h1'
    obtain ⟨hvn, hv⟩ := h1'
    rw [hg]
    dsimp only
    have hvn' : sp.node.vproof = none := by simpa using hvn
    split_ifs at hv with ha hb hc
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha),
        ite_eq_left_of_eq_true _ _ (eq_true hb)]; simpa using hb.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha),
        ite_eq_right_of_eq_false _ _ (eq_false hb),
        ite_eq_left_of_eq_true _ _ (eq_true hc)]; simpa using hc.2.1
    · rw [hvn'] at hv; simp at hv
    · rw [hvn'] at hv; simp at hv

theorem view_nowEnterView_ok {Pr Mr Pv Mv Nonce M : Type}
    (rpcall : AbstractHotStuffRound.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (rcodec : Codec.Bytes Mr)
    (rst : AbstractHotStuffRound.State Pr) (id : NodeID) (evt : Event)
    (rnode : AbstractHotStuffRound.Node)
    (vpcall : AbstractHSViewChangeVote.PrivateCall Pv)
    (vcodec : Codec.Bytes Mv) (vst : AbstractHSViewChangeVote.State Pv)
    (vnode : AbstractHSViewChangeVote.Node)
    (codec : Codec.Bytes M) (qy : HotStuffViewImplementation.Query2)
    (hR : AbstractHotStuffRound.NowEnterViewOk rpcall crypto rcodec rst id evt
      rnode qy.first.nowEnterView)
    (hV : AbstractHSViewChangeVote.NowEnterViewOk vpcall vcodec vst evt vnode
      qy.second.nowEnterView) :
    AbstractHotStuffView.NowEnterViewOk evt
      (HotStuffViewImplementation.interface codec evt qy).nowEnterView := by
  intro r hs
  simp only [HotStuffViewImplementation.interface] at hs ⊢
  generalize hc : qy.second.nowEnterView
    (HotStuffViewImplementation.routedCheck qy r.checkEarlierCertificate)
    r.checkEntry () = c at hs ⊢
  cases c with
  | some p =>
    obtain ⟨h1, -⟩ := hV (HotStuffViewImplementation.routedCheck qy
      r.checkEarlierCertificate) r.checkEntry
    rw [hc] at h1
    obtain ⟨hvn, hacc⟩ := h1.mp rfl
    cases evt with
    | interrupt => exact hacc.elim
    | timeout t => exact hacc.elim
    | message msg sigs =>
      obtain ⟨-, hV2⟩ := hV (HotStuffViewImplementation.routedCheck qy
        r.checkEarlierCertificate) r.checkEntry
      rw [hc] at hV2
      have hp := hV2 rfl
      simp only [Option.get!_some] at hp
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or,
        Option.get!_some]
      refine ⟨trivial, Or.inl ?_⟩
      rcases hacc with hacc | hacc
      · rw [hp.1 hacc]
        obtain ⟨-, -, -, hen, -⟩ := hacc
        exact hen hvn
      · rw [hp.2 hacc]
        exact hacc.2.2.1
  | none =>
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or]
      at hs ⊢
    simp only [HotStuffViewImplementation.roundEntry] at hs ⊢
    generalize he : qy.first.nowEnterView r.unseal_ (fun () => false) = e
      at hs ⊢
    cases e with
    | none => simp at hs
    | some x =>
      have hu := round_nowEnterView_unseals rpcall crypto rcodec rst id evt
        rnode _ hR r.unseal_ (fun () => false) (by rw [he]; rfl)
      rw [he] at hu
      obtain ⟨⟨msg, sigs, rfl⟩, hu2⟩ := hu
      refine ⟨trivial, Or.inr ⟨x.1, hu2, ?_⟩⟩
      simp only [Option.bind_some] at hs ⊢
      simp only [AbstractHotStuffView.proposalEntry,
        HotStuffViewImplementation.proposalEntry] at hs ⊢
      exact (Option.some_get! _ hs).symm

theorem view_messageViewProof_round {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (id : NodeID) (n : Node) (u : PreprepareAPI.UnsealQ) (stopped : Bool)
    (msg : Runtime.Message) (sigs : List Runtime.Signature)
    (hvn1 : n.first.vproof = none) :
    AbstractHotStuffView.messageViewProof
      (interpretPrivateCall pcall0 codec) u stopped (interpretPrivate st)
      id msg sigs =
      (AbstractHotStuffRound.nextMessageViewProof u stopped
        (applyCodec pcall0 codec).first crypto (AbstractProtocol2Sum.codec1 codec)
        (AbstractHotStuffRound.proxy u (applyCodec pcall0 codec).first
          crypto (AbstractProtocol2Sum.state1 st) n.first)
        id (.message msg sigs)).map (·.1) := by
  simp only [AbstractHotStuffView.messageViewProof,
    AbstractHotStuffRound.nextMessageViewProof, AbstractHotStuffRound.proxy,
    AbstractProtocol2Sum.state1, interpretPrivateCall_vproof,
    interpretPrivateCall_pproof, interpretViewProof, interpretProposalProof,
    interpretPrivate, hvn1, Option.isNone_none, and_true]
  cases hd : codec.dec msg with
  | none =>
    simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
      SumCodec2.decode1, hd]
  | some v =>
    cases v with
    | second w =>
      simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
        SumCodec2.decode1, hd]
    | first b =>
      have hdec1 : ((AbstractProtocol2Sum.codec1 codec).dec msg).isSome =
          true := by
        simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
          SumCodec2.decode1, hd]
      simp only [hdec1, ↓reduceIte]
      generalize (applyCodec pcall0 codec).first.vproof u
        st.extra.first.priv id msg sigs = VP
      generalize (applyCodec pcall0 codec).first.pproof u
        st.extra.first.priv id msg sigs = PP
      cases VP <;> cases PP <;> cases stopped <;> simp <;> split_ifs <;> simp_all

theorem view_nowEnterView_complete {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (qy : Query) (n : Node)
    (hR : AbstractHotStuffRound.NowEnterViewOk (applyCodec pcall0 codec).first
      crypto (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
      id evt n.first qy.first.nowEnterView) :
    AbstractHotStuffView.NowEnterViewComplete (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st)
      (interpretNodeHelper n) id evt
      (HotStuffViewImplementation.interface codec evt qy).nowEnterView := by
  intro r
  cases evt with
  | interrupt => trivial
  | timeout t => trivial
  | message msg sigs =>
  intro hvn hsome
  have hvn1 : n.first.vproof = none := by simpa [interpretNodeHelper] using hvn
  have hk := hR r.unseal_ (fun () => false)
  simp only [HotStuffViewImplementation.interface,
    HotStuffViewImplementation.roundEntry]
  generalize he : qy.first.nowEnterView r.unseal_ (fun () => false) = e at hk ⊢
  obtain ⟨hk1, hk2⟩ := hk
  have hpn : (AbstractHotStuffRound.proxy r.unseal_ (applyCodec pcall0 codec).first
      crypto (AbstractProtocol2Sum.state1 st) n.first).node.vproof = none := hvn1
  simp only [hpn, Option.isNone_none, Bool.true_and] at hk1 hk2
  simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra] at hsome
  have hM : AbstractHotStuffView.messageViewProof
      (interpretPrivateCall pcall0 codec) r.unseal_ false (interpretPrivate st)
      id msg sigs =
      (AbstractHotStuffRound.nextMessageViewProof r.unseal_ false
        (applyCodec pcall0 codec).first crypto (AbstractProtocol2Sum.codec1 codec)
        (AbstractHotStuffRound.proxy r.unseal_ (applyCodec pcall0 codec).first
          crypto (AbstractProtocol2Sum.state1 st) n.first)
        id (.message msg sigs)).map (·.1) := by
    simp only [AbstractHotStuffView.messageViewProof,
      AbstractHotStuffRound.nextMessageViewProof, AbstractHotStuffRound.proxy,
      AbstractProtocol2Sum.state1, interpretPrivateCall_vproof,
      interpretPrivateCall_pproof, interpretViewProof, interpretProposalProof,
      interpretPrivate, hvn1, Option.isNone_none, and_true]
    cases hd : codec.dec msg with
    | none =>
      simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
        SumCodec2.decode1, hd]
    | some u =>
      cases u with
      | second w =>
        simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
          SumCodec2.decode1, hd]
      | first b =>
        have hdec1 : ((AbstractProtocol2Sum.codec1 codec).dec msg).isSome =
            true := by
          simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
            SumCodec2.decode1, hd]
        simp only [hdec1, ↓reduceIte]
        generalize (applyCodec pcall0 codec).first.vproof r.unseal_
          st.extra.first.priv id msg sigs = VP
        generalize (applyCodec pcall0 codec).first.pproof r.unseal_
          st.extra.first.priv id msg sigs = PP
        cases VP <;> cases PP <;> simp <;> split_ifs <;> simp_all
  rw [hM] at hsome
  generalize AbstractHotStuffRound.nextMessageViewProof r.unseal_ false
    (applyCodec pcall0 codec).first crypto (AbstractProtocol2Sum.codec1 codec)
    (AbstractHotStuffRound.proxy r.unseal_ (applyCodec pcall0 codec).first
      crypto (AbstractProtocol2Sum.state1 st) n.first)
    id (.message msg sigs) = N at hk1 hk2 hsome
  cases N with
  | none => simp at hsome
  | some y =>
    have hes : e.isSome = true := by simpa using hk1
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp hes
    have hx := hk2 rfl
    simp only [Option.get!_some] at hx
    subst hx
    simp only [Option.map_some, Option.bind_some] at hsome
    simp only [Option.bind_some, HotStuffViewImplementation.proposalEntry]
    simp only [AbstractHotStuffView.proposalEntry] at hsome
    cases hq : qy.second.nowEnterView
      (HotStuffViewImplementation.routedCheck qy r.checkEarlierCertificate)
      r.checkEntry () <;> simp [hsome]

theorem view_mvp_not_first {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Runtime.Signature)
    (unseal_ : PreprepareAPI.UnsealQ)
    (hd : ∀ b, codec.dec msg ≠ some (.first b)) :
    AbstractHotStuffView.messageViewProof (interpretPrivateCall pcall0 codec)
      unseal_ false (interpretPrivate st) id msg sigs = none := by
  simp only [AbstractHotStuffView.messageViewProof, interpretPrivateCall_vproof,
    interpretPrivateCall_pproof, interpretViewProof, interpretProposalProof]
  all_goals (cases h : codec.dec msg with
    | none => simp
    | some u =>
      cases u with
      | first b => exact absurd h (hd b)
      | second w => simp)

theorem view_roundEntry_eq {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Runtime.Signature)
    (qy : Query) (n : Node) (r : HotStuffViewAPI.Reads)
    (hR : AbstractHotStuffRound.NowEnterViewOk (applyCodec pcall0 codec).first
      crypto (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
      id (.message msg sigs) n.first qy.first.nowEnterView)
    (hvn1 : n.first.vproof = none) :
    HotStuffViewImplementation.roundEntry qy r.unseal_ =
      (AbstractHotStuffView.messageViewProof (interpretPrivateCall pcall0 codec)
        r.unseal_ false (interpretPrivate st) id msg sigs).bind
        AbstractHotStuffView.proposalEntry := by
  have hk := hR r.unseal_ (fun () => false)
  simp only [HotStuffViewImplementation.roundEntry]
  generalize he : qy.first.nowEnterView r.unseal_ (fun () => false) = e at hk ⊢
  obtain ⟨hk1, hk2⟩ := hk
  have hpn : (AbstractHotStuffRound.proxy r.unseal_ (applyCodec pcall0 codec).first
      crypto (AbstractProtocol2Sum.state1 st) n.first).node.vproof = none := hvn1
  simp only [hpn, Option.isNone_none, Bool.true_and] at hk1 hk2
  have hM : AbstractHotStuffView.messageViewProof
      (interpretPrivateCall pcall0 codec) r.unseal_ false (interpretPrivate st)
      id msg sigs =
      (AbstractHotStuffRound.nextMessageViewProof r.unseal_ false
        (applyCodec pcall0 codec).first crypto (AbstractProtocol2Sum.codec1 codec)
        (AbstractHotStuffRound.proxy r.unseal_ (applyCodec pcall0 codec).first
          crypto (AbstractProtocol2Sum.state1 st) n.first)
        id (.message msg sigs)).map (·.1) := by
    simp only [AbstractHotStuffView.messageViewProof,
      AbstractHotStuffRound.nextMessageViewProof, AbstractHotStuffRound.proxy,
      AbstractProtocol2Sum.state1, interpretPrivateCall_vproof,
      interpretPrivateCall_pproof, interpretViewProof, interpretProposalProof,
      interpretPrivate, hvn1, Option.isNone_none, and_true]
    cases hd : codec.dec msg with
    | none =>
      simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
        SumCodec2.decode1, hd]
    | some u =>
      cases u with
      | second w =>
        simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
          SumCodec2.decode1, hd]
      | first b =>
        have hdec1 : ((AbstractProtocol2Sum.codec1 codec).dec msg).isSome =
            true := by
          simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
            SumCodec2.decode1, hd]
        simp only [hdec1, ↓reduceIte]
        generalize (applyCodec pcall0 codec).first.vproof r.unseal_
          st.extra.first.priv id msg sigs = VP
        generalize (applyCodec pcall0 codec).first.pproof r.unseal_
          st.extra.first.priv id msg sigs = PP
        cases VP <;> cases PP <;> simp <;> split_ifs <;> simp_all
  rw [hM]
  generalize AbstractHotStuffRound.nextMessageViewProof r.unseal_ false
    (applyCodec pcall0 codec).first crypto (AbstractProtocol2Sum.codec1 codec)
    (AbstractHotStuffRound.proxy r.unseal_ (applyCodec pcall0 codec).first
      crypto (AbstractProtocol2Sum.state1 st) n.first)
    id (.message msg sigs) = N at hk1 hk2
  cases N with
  | none =>
    cases e with
    | none => rfl
    | some x => simp at hk1
  | some y =>
    cases e with
    | none => simp at hk1
    | some x =>
      have hx := hk2 rfl
      simp only [Option.get!_some] at hx
      subst hx
      simp [HotStuffViewImplementation.proposalEntry,
        AbstractHotStuffView.proposalEntry]

theorem view_nowEnterView_exact {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (qy : Query) (n : Node)
    (hn : st.nodes[id]! = some n) (hid : id < st.nodes.length)
    (hR : AbstractHotStuffRound.NowEnterViewOk (applyCodec pcall0 codec).first
      crypto (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
      id evt n.first qy.first.nowEnterView)
    (hV : AbstractHSViewChangeVote.NowEnterViewOk (applyCodec pcall0 codec).second
      (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st) evt
      n.second qy.second.nowEnterView) :
    AbstractHotStuffView.NowEnterViewExact (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st)
      (interpretNodeHelper n) id evt
      (HotStuffViewImplementation.interface codec evt qy).nowEnterView := by
  intro r
  cases evt with
  | interrupt => trivial
  | timeout t => trivial
  | message msg sigs =>
  simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
    HotStuffViewImplementation.interface,
    Option.orElse_eq_orElse, Option.orElse_eq_or]
  have hv := hV (HotStuffViewImplementation.routedCheck qy
    r.checkEarlierCertificate) r.checkEntry
  generalize hc : qy.second.nowEnterView (HotStuffViewImplementation.routedCheck
    qy r.checkEarlierCertificate) r.checkEntry () = c at hv ⊢
  obtain ⟨hv1, hv2⟩ := hv
  have hRE : (if (interpretNodeHelper n).vproof.isNone = true then
      (AbstractHotStuffView.messageViewProof (interpretPrivateCall pcall0 codec)
        r.unseal_ false (interpretPrivate st) id msg sigs).bind
        AbstractHotStuffView.proposalEntry else none) =
      HotStuffViewImplementation.roundEntry qy r.unseal_ := by
    have hiv : (interpretNodeHelper n).vproof = n.first.vproof := rfl
    rw [hiv]
    cases h1v : n.first.vproof with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      exact (view_roundEntry_eq pcall0 crypto codec st id msg sigs qy n r hR
        h1v).symm
    | some x =>
      have hk := (hR r.unseal_ (fun () => false)).1
      have hpn : (AbstractHotStuffRound.proxy r.unseal_
          (applyCodec pcall0 codec).first crypto (AbstractProtocol2Sum.state1 st)
          n.first).node.vproof = some x := h1v
      simp only [hpn, Option.isNone_some, Bool.false_and] at hk
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        HotStuffViewImplementation.roundEntry]
      cases he : qy.first.nowEnterView r.unseal_ (fun () => false) with
      | none => rfl
      | some y => rw [he] at hk; simp at hk
  simp only [hRE]
  have hlen : (AbstractProtocol2Sum.nodes2 st.nodes).length = st.nodes.length := by
    exact (AbstractProtocol2Sum.nodes2_spec st.nodes).symm
  cases hd : codec.dec msg with
  | some u =>
    cases u with
    | first b =>
      have hcn : c = none := by
        cases c with
        | none => rfl
        | some p =>
          obtain ⟨-, hacc⟩ := hv1.mp rfl
          obtain ⟨hdec, -⟩ | ⟨-, -, -, hdec, -⟩ := hacc
          all_goals simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
            SumCodec2.decode2, hd] at hdec
      subst hcn
      simp only [Option.none_or]
      refine ⟨fun _ => by first | trivial | rfl, fun p hp => Or.inl hp, ?_⟩
      intro _ _ p hpe _
      simp [interpretPrivateCall_eproof, interpretEntryProof, hd] at hpe
    | second w =>
      have hre : HotStuffViewImplementation.roundEntry qy r.unseal_ = none := by
        rw [← hRE, view_mvp_not_first pcall0 codec st id msg sigs r.unseal_
          (by intro b; rw [hd]; simp)]
        split <;> rfl
      rw [hre]
      simp only [Option.isSome_none, Bool.false_eq_true, false_implies,
        Option.or_none, true_and, reduceCtorEq, false_or]
      refine ⟨?_, ?_⟩
      swap
      ·
        intro _ he p hpe hck
        have hvn : n.second.vproof.isNone = true := by
          simpa [interpretNodeHelper] using he
        simp only [interpretPrivateCall_eproof, interpretEntryProof,
          interpretPrivate, hd, hid, hn, Option.isSome_some, Option.get!_some,
          true_and] at hpe
        split at hpe
        · rename_i hg
          obtain ⟨hvote, hsrc⟩ := hg
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hvote
          simp only [hv, Option.get!_some] at hsrc hpe
          by_cases hme : AbstractHSViewChangeVote.MessageEnterOk
              (applyCodec pcall0 codec).second n.second
              (if st.nodes[v.src]!.isSome = true then
                some st.nodes[v.src]!.get!.second else none) v
              (fun _ => Runtime.Future.const true)
          · simp only [hme, ↓reduceIte, Option.some.injEq] at hpe
            subst hpe
            have hsn : (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
                (AbstractProtocol2Sum.state2 st) (.message msg sigs) n.second).snode =
                (if st.nodes[v.src]!.isSome = true then
                  some st.nodes[v.src]!.get!.second else none) := by
              simp only [AbstractHSViewChangeVote.proxy, hv, Option.isSome_some,
                Option.get!_some, ↓reduceIte, AbstractProtocol2Sum.state2, hlen, hsrc,
                nodes2_getElem!]
              cases st.nodes[v.src]! <;> simp
            have hacc := hv1.mpr ⟨hvn, Or.inl ⟨by
              simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
                SumCodec2.decode2, hd], by simp [hv],
              by simp only [hv, Option.get!_some]; rw [← hlen] at hsrc; exact hsrc,
              by
                simp only [hv, Option.get!_some]
                exact ⟨fun _ => hck, by rw [hsn]; exact hme.2⟩⟩⟩
            obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp hacc
            have hp := hv2 (by rw [hcv]; rfl)
            obtain ⟨-, hor⟩ := hv1.mp (by rw [hcv]; rfl)
            subst hcv
            rcases hor with hAV | hAE
            · have hp1 := hp.1 hAV
              simp only [Option.get!_some, hv] at hp1
              rw [hp1]
            · have h5 := hAE.2.2.2.2
              simp [hv] at h5
          · simp only [hme, ↓reduceIte, reduceCtorEq] at hpe
        · split at hpe
          · cases hpe
          · rename_i hg2
            have hvt : (applyCodec pcall0 codec).second.vote msg sigs = none := by
              simpa using hg2
            have hacc := hv1.mpr ⟨hvn, Or.inr ⟨by simp [hpe], hvn,
              by simpa [hpe] using hck,
              by simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
                SumCodec2.decode2, hd], by simp [hvt]⟩⟩
            obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp hacc
            have hp := hv2 (by rw [hcv]; rfl)
            obtain ⟨-, hor⟩ := hv1.mp (by rw [hcv]; rfl)
            subst hcv
            rcases hor with hAV | hAE
            · obtain ⟨-, h5, -⟩ := hAV
              simp [hvt] at h5
            · have hp2 := hp.2 hAE
              simp only [Option.get!_some, hpe] at hp2
              rw [hp2]
      intro p hp
      subst hp
      obtain ⟨hvn, hacc⟩ := hv1.mp rfl
      have hp := hv2 rfl
      simp only [Option.get!_some] at hp
      have hvn' : n.second.vproof = none := Option.isNone_iff_eq_none.mp hvn
      rcases hacc with hacc | hacc
      swap
      · rw [hp.2 hacc]
        obtain ⟨hes, -, hck, -, hvt⟩ := hacc
        have hvt' : (applyCodec pcall0 codec).second.vote msg sigs = none := by
          simpa using hvt
        refine ⟨by simp [interpretNodeHelper, hvn'], ?_, hck⟩
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hes
        simp [interpretPrivateCall_eproof, interpretEntryProof, interpretPrivate,
          hd, hvt', he]
      replace hp := hp.1 hacc
      subst hp
      obtain ⟨-, hvote, hsrc, hen⟩ := hacc
      refine ⟨by simp [interpretNodeHelper, hvn'], ?_, hen.1 hvn⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hvote
      simp only [hv, Option.get!_some] at hsrc hen ⊢
      have hsrc' : v.src < st.nodes.length := by rw [← hlen]; exact hsrc
      have hsn : (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
          (AbstractProtocol2Sum.state2 st) (.message msg sigs) n.second).snode =
          (if st.nodes[v.src]!.isSome = true then
            some st.nodes[v.src]!.get!.second else none) := by
        simp only [AbstractHSViewChangeVote.proxy, hv, Option.isSome_some,
          Option.get!_some, ↓reduceIte, AbstractProtocol2Sum.state2, hlen, hsrc',
          nodes2_getElem!]
        cases st.nodes[v.src]! <;> simp
      have hME : AbstractHSViewChangeVote.MessageEnterOk
          (applyCodec pcall0 codec).second n.second
          (if st.nodes[v.src]!.isSome = true then
            some st.nodes[v.src]!.get!.second else none) v
          (fun _ => Runtime.Future.const true) :=
        ⟨fun _ => rfl, by rw [← hsn]; exact hen.2⟩
      simp only [interpretPrivateCall_eproof, interpretEntryProof,
        interpretPrivate, hd, hv, Option.isSome_some, Option.get!_some, hid, hn,
        hsrc', true_and, ↓reduceIte, hME]
  | none =>
    have hcn : c = none := by
      cases c with
      | none => rfl
      | some p =>
        obtain ⟨-, hacc⟩ := hv1.mp rfl
        obtain ⟨hdec, -⟩ | ⟨-, -, -, hdec, -⟩ := hacc
        all_goals simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
          SumCodec2.decode2, hd] at hdec
    have hre : HotStuffViewImplementation.roundEntry qy r.unseal_ = none := by
      rw [← hRE, view_mvp_not_first pcall0 codec st id msg sigs r.unseal_
        (by intro b; rw [hd]; simp)]
      split <;> rfl
    subst hcn
    rw [hre]
    refine ⟨by simp, by simp, ?_⟩
    intro _ _ p hpe _
    simp [interpretPrivateCall_eproof, interpretEntryProof, hd] at hpe

theorem view_nowProposal_ok {Pr Nonce M : Type}
    (rpcall : AbstractHotStuffRound.PrivateCall Pr)
    (crypto : Cryptosystem Nonce)
    (rst : AbstractHotStuffRound.State Pr) (id : NodeID) (evt : Event)
    (rnode : AbstractHotStuffRound.Node)
    (codec : Codec.Bytes M) (qy : HotStuffViewImplementation.Query2)
    (hR : AbstractHotStuffRound.NowVotedOk rpcall crypto rst id evt
      rnode qy.first.nowVoted) :
    AbstractHotStuffView.NowProposalOk evt
      (HotStuffViewImplementation.interface codec evt qy).nowProposal := by
  intro r hs
  simp only [HotStuffViewImplementation.interface,
    HotStuffViewImplementation.nowProposal] at hs ⊢
  have hR' := hR r.unseal_
  unfold AbstractHotStuffRound.NowVotedOkAt at hR'
  generalize he : qy.first.nowVoted r.unseal_ = e at hs hR' ⊢
  cases e with
  | none => simp at hs
  | some x =>
    have hu : (∃ msg sigs, evt = .message msg sigs) ∧
        (r.unseal_ x.1 ()).isSome = true := by
      cases evt with
      | message msg sigs =>
        refine ⟨⟨msg, sigs, rfl⟩, ?_⟩
        dsimp only at hR'
        split at hR'
        · rename_i hc
          simp only [Option.some.injEq] at hR'
          subst hR'
          exact hc.2
        · simp at hR'
      | _ => simp at hR'
    obtain ⟨⟨msg, sigs, rfl⟩, hu2⟩ := hu
    simp only [Option.bind_some, Option.get!_some] at hs hu2 ⊢
    refine ⟨trivial, ?_⟩
    cases hd : HotStuffBlock.decodeProposal x.1 with
    | none => rw [hd] at hs; simp at hs
    | some p =>
      rw [hd] at hs
      simp only [Option.bind_some] at hs ⊢
      refine ⟨x.1, p, hu2, hd, ?_⟩
      cases hq : p.highQC with
      | none => simp
      | some c =>
        rw [hq] at hs
        simp only at hs ⊢
        cases hv : r.checkEarlierCertificate c () with
        | none => rw [hv] at hs; simp at hs
        | some v => simp [hv]

theorem view_nowProposal_exact {Pr Nonce M Pv : Type}
    (rpcall : AbstractHotStuffRound.PrivateCall Pr)
    (crypto : Cryptosystem Nonce)
    (rst : AbstractHotStuffRound.State Pr) (id : NodeID) (evt : Event)
    (rnode : AbstractHotStuffRound.Node)
    (codec : Codec.Bytes M) (qy : HotStuffViewImplementation.Query2)
    (hR : AbstractHotStuffRound.NowVotedOk rpcall crypto rst id evt
      rnode qy.first.nowVoted)
    (vpcall : AbstractHotStuffView.PrivateCall Pv) (vpriv : Pv)
    (hpp : ∀ u msg sigs pay, vpcall.pproof u vpriv id msg sigs = some pay →
      rpcall.pproof u rst.extra.priv id msg sigs = some pay) :
    AbstractHotStuffView.NowProposalExact vpcall vpriv id evt
      (HotStuffViewImplementation.interface codec evt qy).nowProposal := by
  intro r
  cases evt with
  | message msg sigs =>
    intro pay hp hu
    have hR' := hR r.unseal_
    unfold AbstractHotStuffRound.NowVotedOkAt at hR'
    have hrp : rpcall.pproof r.unseal_ (AbstractHotStuffRound.proxy r.unseal_
        rpcall crypto rst rnode).extra.priv id msg sigs = some pay :=
      hpp _ _ _ _ hp
    simp only [hrp, Option.isSome_some, Option.get!_some, hu, and_self,
      ↓reduceIte] at hR'
    simp only [HotStuffViewImplementation.interface,
      HotStuffViewImplementation.nowProposal, hR', Option.bind_some]
    rfl
  | _ => trivial

theorem query_sendFreshPartition_eq {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2))
    (st : State P1 P2) (p : Option ValueCertificate) :
    AbstractHotStuffView.sendFreshPartition
      (ProofBuilder.semiInterpretNodes interpretNode codec st) p =
      AbstractHSViewChangeVote.sendFreshPartition
        (AbstractProtocol2Sum.nodes2 st.nodes) p := by
  have hl := AbstractProtocol2Sum.nodes2_spec st.nodes
  apply List.ext_getElem
  · simp [AbstractHotStuffView.sendFreshPartition,
      AbstractHSViewChangeVote.sendFreshPartition,
      ProofBuilder.semiInterpretNodes, hl, -AbstractProtocol2Sum.nodes1_length,
      -AbstractProtocol2Sum.nodes2_length]
  · intro i h1 h2
    simp only [AbstractHotStuffView.sendFreshPartition,
      AbstractHSViewChangeVote.sendFreshPartition,
      ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    have hi : i < st.nodes.length := by
      simpa [AbstractHotStuffView.sendFreshPartition,
        ProofBuilder.semiInterpretNodes] using h1
    simp only [nodes2_getElem]
    cases hx : st.nodes[i] with
    | none => simp
    | some x =>
      simp only [Option.isSome_some, Option.get!_some,
        Option.map_some, Bool.true_and, interpretNode, interpretNodeHelper]
      by_cases hs : x.second.send.isSome = true
      · obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hs
        simp [hs', AbstractHotStuffView.SendFresh,
          AbstractHSViewChangeVote.SendFresh]
      · simp only [Bool.not_eq_true] at hs
        simp [hs]

theorem query_nodesSendsFresh_iff {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2))
    (st : State P1 P2) (p : Option ValueCertificate) :
    AbstractHotStuffView.NodesSendsFresh
      (ProofBuilder.semiInterpretNodes interpretNode codec st) p ↔
      AbstractHSViewChangeVote.PrepareCertificateFresh
        (AbstractProtocol2Sum.nodes2 st.nodes) p := by
  simp only [AbstractHotStuffView.NodesSendsFresh,
    AbstractHSViewChangeVote.PrepareCertificateFresh,
    query_sendFreshPartition_eq, seqHonest_semiInterpretNodes,
    seqHonest_nodes2]

theorem query_routed_localizes {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (qy : Query) (id : NodeID) (evt : Event)
    (h1 : Invar crypto codec st)
    (h3 : AbstractHotStuffRound.QueryValidHelper
      (applyCodec pcall0 codec).first crypto (AbstractProtocol2Sum.codec1 codec)
      (AbstractProtocol2Sum.state1 st) id evt qy.first)
    (h4 : qy.second.getView () =
      (AbstractProtocol2Sum.state2 st).extra.params.view)
    (eccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (epcertx : ValueCertificate → Option ViewValue)
    (hloc : ∀ c, c.view ≠ st.extra.first.params.view →
      eccheck c () = epcertx c) (cert : ValueCertificate) :
    HotStuffViewImplementation.routedCheck qy eccheck cert () =
      AbstractHotStuffView.privateCertificateValue
        (interpretPrivateCall pcall0 codec) epcertx (interpretPrivate st)
        st.extra.first.params.view cert := by
  obtain ⟨-, -, -, -, -, -, -, hany, -, -, -, -, -, hLP, hLPC, hLC, -⟩ := h3
  have hview : qy.second.getView () = st.extra.first.params.view := by
    rw [h4]; exact h1.2.1.symm
  simp only [HotStuffViewImplementation.routedCheck,
    HotStuffViewImplementation.checkCertificate,
    AbstractHotStuffView.privateCertificateValue, hview]
  split_ifs with hv
  · rw [hany cert, hLP cert, hLPC cert, hLC cert]
    simp only [AbstractHotStuffView.anyCertx, query_firstSome_eq]
    rfl
  · exact hloc cert hv

theorem query_localizes_core (pcertx : ValueCertificate → Option ViewValue)
    (pc : Option (Option ValueCertificate))
    (res : Option (Option (ViewValue × ValueCertificate)))
    (e1 : pc.isSome = res.isSome)
    (e2 : pc.isSome = true → (pc.get!.isNone = true →
        res.get!.isNone = true) ∧ (pc.get!.isSome = true →
      res.get!.isSome = true ∧ res.get!.get!.2 = pc.get!.get! ∧
      some res.get!.get!.1 = pcertx pc.get!.get! ∧
      (pcertx pc.get!.get!).isSome = true)) :
    let vres := res.map (Option.map (fun x => (x.2, x.1)))
    (pc.isSome = true ↔ vres.isSome = true) ∧
    (pc.isSome = true → (pc.get!.isNone = true → vres.get!.isNone = true) ∧
      (pc.get!.isSome = true → vres.get!.isSome = true ∧
        vres.get!.get!.1 = pc.get!.get! ∧
        some vres.get!.get!.2 = pcertx pc.get!.get!)) := by
  intro vres
  rcases pc with _ | (_ | c) <;> rcases res with _ | (_ | ⟨v, c'⟩) <;>
    simp_all [vres]

theorem reachable_query_sendable_new_view {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (qy : Query) (n : Node)
    (h1 : Invar crypto codec st) (hn : st.nodes[id]! = some n)
    (hid : id < st.nodes.length)
    (h3 : AbstractHotStuffRound.QueryValidHelper
      (applyCodec pcall0 codec).first crypto (AbstractProtocol2Sum.codec1 codec)
      (AbstractProtocol2Sum.state1 st) id evt qy.first)
    (h4 : AbstractHSViewChangeVote.QueryValidHelper
      (applyCodec pcall0 codec).second (AbstractProtocol2Sum.codec2 codec)
      (AbstractProtocol2Sum.state2 st) id evt qy.second) :
    AbstractHotStuffView.NowViewChangeCertificateOk
      (interpretPrivateCall pcall0 codec) codec
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st) id evt (interpretNodeHelper n)
      (HotStuffViewImplementation.interface codec evt
        qy).nowViewChangeCertificate := by
  intro r epcertx
  have h3' := h3
  obtain ⟨-, -, -, -, -, -, -, hany, -, -, -, -, -, hLP, hLPC, hLC, -⟩ := h3'
  obtain ⟨hview, hnodeV, -, -, -, -⟩ := h4
  have hl2 := AbstractProtocol2Sum.nodes2_spec st.nodes
  have hn2 : (AbstractProtocol2Sum.state2 st).nodes[id]! = some n.second :=
    by simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
      Option.map_some]
  have hhon2 : HonestNode (AbstractProtocol2Sum.state2 st).nodes id
      n.second := honestNode_iff_get!.2
    ⟨by simpa [AbstractProtocol2Sum.state2] using hid, by rw [hn2]; rfl,
      by rw [hn2]; rfl⟩
  obtain ⟨-, hNSM, -, -, -⟩ := hnodeV n.second hhon2
  have hview' : qy.second.getView () = st.extra.second.params.view := hview
  have hcc : ∀ ec, checkPrepareCertificate st.extra.second.params.view
      st.extra.first.priv (roundAnyCertx (applyCodec pcall0 codec).first) ec =
      HotStuffViewImplementation.routedCheck qy ec := by
    intro ec; funext cert; (first | funext u | ext u : 2); cases u
    simp only [checkPrepareCertificate, HotStuffViewImplementation.routedCheck,
      HotStuffViewImplementation.checkCertificate, hview']
    split_ifs
    · rw [hany cert, hLP cert, hLPC cert, hLC cert]; rfl
    · rfl
  generalize hcd : HotStuffViewImplementation.routedCheck qy
    r.checkEarlierCertificate = ccheck at hcc
  generalize hpx : AbstractHotStuffView.privateCertificateValue
    (interpretPrivateCall pcall0 codec) epcertx
    (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).extra.priv
    (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).extra.params.view = pcertx
  have hN := hNSM ccheck r.checkEntry pcertx
  simp only [AbstractHSViewChangeVote.NowSendableMessageOkAt] at hN
  obtain ⟨hiff, hgood⟩ := hN
  simp only [AbstractHotStuffView.NowViewChangeCertificateOkAt,
    HotStuffViewImplementation.interface,
    HotStuffViewImplementation.nowViewChangeCertificate, hcd, hpx]
  generalize hnsm : qy.second.nowSendableMessage ccheck r.checkEntry () = nsm
    at hiff hgood ⊢
  have hcc0 := (hcc r.checkEarlierCertificate).trans hcd
  clear hcc
  cases evt with
  | interrupt =>
    simp only [AbstractHSViewChangeVote.MessageReceiveOk, iff_false] at hiff
    simp [hiff, AbstractHotStuffView.NewViewReceiveTransitionOk]
  | timeout t =>
    simp only [AbstractHSViewChangeVote.MessageReceiveOk, iff_false] at hiff
    simp [hiff, AbstractHotStuffView.NewViewReceiveTransitionOk]
  | message msg sigs =>
  have hmaj : decide (AbstractHotStuffView.MajoritySent
      (ProofBuilder.semiInterpretNodes interpretNode codec st)) =
      decide (AbstractHSViewChangeVote.MajoritySent
        (AbstractProtocol2Sum.nodes2 st.nodes)) :=
    decide_eq_decide.mpr ((majorityViewChangeSent_iff codec st).symm.trans
      (task_majorityViewChangeSent_nodes2 st.nodes))
  have hdec2 : (AbstractProtocol2Sum.codec2 codec).dec msg =
      match codec.dec msg with | some (.second m) => some m | _ => none := rfl
  have hNV : AbstractHotStuffView.NewViewReceiveTransitionOk codec
      (interpretPrivateCall pcall0 codec)
      (AbstractHotStuffView.proxy
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) (interpretNodeHelper n))
      id (.message msg sigs) r.unseal_ r.checkEntry r.checkEarlierCertificate
      ↔ AbstractHSViewChangeVote.MessageReceiveOk
        (applyCodec pcall0 codec).second (AbstractProtocol2Sum.codec2 codec)
        (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
          (AbstractProtocol2Sum.state2 st) (.message msg sigs) n.second).size
        (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
          (AbstractProtocol2Sum.state2 st) (.message msg sigs)
          n.second).xz.msent
        (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
          (AbstractProtocol2Sum.state2 st) (.message msg sigs)
          n.second).extra.priv
        (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
          (AbstractProtocol2Sum.state2 st) (.message msg sigs) n.second).node
        (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
          (AbstractProtocol2Sum.state2 st) (.message msg sigs) n.second).snode
        id (.message msg sigs) ccheck r.checkEntry := by
    have hmajI : decide (MajorityViewChangeSent st.nodes) =
        decide (AbstractHSViewChangeVote.MajoritySent
          (AbstractProtocol2Sum.nodes2 st.nodes)) :=
      decide_eq_decide.mpr (task_majorityViewChangeSent_nodes2 st.nodes)
    cases hd : codec.dec msg with
    | none =>
      simp [AbstractHotStuffView.NewViewReceiveTransitionOk,
        AbstractHSViewChangeVote.MessageReceiveOk, hd, hdec2]
    | some u =>
    cases u with
    | first b =>
      simp [AbstractHotStuffView.NewViewReceiveTransitionOk,
        AbstractHSViewChangeVote.MessageReceiveOk, hd, hdec2,
        interpretPrivateCall, interpretEnterNewView]
    | second v =>
    have hcm : ¬ AbstractHotStuffView.CommitReceiveTransitionOk codec
        (interpretPrivateCall pcall0 codec)
        (AbstractHotStuffView.proxy
          (ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st) (interpretNodeHelper n))
        id (.message msg sigs) r.unseal_ := by
      simp [AbstractHotStuffView.CommitReceiveTransitionOk,
        interpretPrivateCall, interpretCommit, hd]
    have hn' : st.nodes[id]!.get! = n := by rw [hn]; rfl
    generalize hvv : (applyCodec pcall0 codec).second.vote msg sigs = ov
    by_cases hvote : ov.isSome = true ∧ ov.get!.src < st.nodes.length
    swap
    ·
      have hr : ¬ AbstractHSViewChangeVote.MessageReceiveOk
          (applyCodec pcall0 codec).second (AbstractProtocol2Sum.codec2 codec)
          (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
            (AbstractProtocol2Sum.state2 st) (.message msg sigs) n.second).size
          (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
            (AbstractProtocol2Sum.state2 st) (.message msg sigs)
            n.second).xz.msent
          (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
            (AbstractProtocol2Sum.state2 st) (.message msg sigs)
            n.second).extra.priv
          (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
            (AbstractProtocol2Sum.state2 st) (.message msg sigs) n.second).node
          (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
            (AbstractProtocol2Sum.state2 st) (.message msg sigs) n.second).snode
          id (.message msg sigs) ccheck r.checkEntry := by
        simp only [AbstractHSViewChangeVote.MessageReceiveOk,
          AbstractHSViewChangeVote.proxy, AbstractProtocol2Sum.state2, hvv]
        rintro ⟨-, h1', h2', -⟩
        exact hvote ⟨h1', by simpa using h2'⟩
      simp only [hr, iff_false]
      rintro ⟨-, hs, -⟩
      simp only [interpretPrivateCall, interpretEnterNewView, hvv] at hs
      split_ifs at hs with hc <;>
        first
        | exact hvote ⟨hc.2.2.1, hc.2.2.2.1⟩
        | simp at hs
    have hsn : (match st.nodes[ov.get!.src]! with
        | some n => some n.second
        | none => none) =
        (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
          (AbstractProtocol2Sum.state2 st) (.message msg sigs) n.second).snode
        := by
      simp only [AbstractHSViewChangeVote.proxy, AbstractProtocol2Sum.state2,
        hvv, hvote.1, ↓reduceIte, nodes2_getElem!]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hvote.2))]
      cases st.nodes[ov.get!.src]! <;> rfl
    have hmsI : (AbstractHotStuffView.summarize st.time st.delay
        (ProofBuilder.semiInterpretNodes interpretNode codec st)).msent =
        (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
          (AbstractProtocol2Sum.state2 st) (.message msg sigs)
          n.second).xz.msent := hmaj
    have hsz : (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
        (AbstractProtocol2Sum.state2 st) (.message msg sigs) n.second).size =
        st.nodes.length := by
      simp [AbstractHSViewChangeVote.proxy, AbstractProtocol2Sum.state2]
    have hmsH : (AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
        (AbstractProtocol2Sum.state2 st) (.message msg sigs) n.second).xz.msent
        = decide (MajorityViewChangeSent st.nodes) := hmajI.symm
    rw [hsz, ← hsn, hmsH]
    simp only [AbstractHotStuffView.NewViewReceiveTransitionOk,
      AbstractHotStuffView.proxy, ProofBuilder.semiInterpretStateExtra,
      interpretExtra, interpretPrivate, interpretPrivateCall,
      interpretEnterNewView, AbstractHSViewChangeVote.MessageReceiveOk,
      AbstractHSViewChangeVote.proxy, hcc0, hdec2, hd, hvv, hn', hid,
      hvote, hmsI]
    have hmsE : (AbstractHSViewChangeVote.summarize
        (AbstractProtocol2Sum.state2 st).nodes).msent =
        decide (MajorityViewChangeSent st.nodes) := hmajI.symm
    rw [hmsE]
    constructor
    · rintro ⟨-, hsome, -, -, -, -⟩
      split_ifs at hsome with hc1 hc2
      · exact hc2
      · simp at hsome
      · simp at hsome
    · intro hR
      obtain ⟨-, -, -, hms, hmo, hnr, hvn⟩ := hR
      have hc1 : True ∧ st.nodes[id]!.isSome = true ∧ True ∧ True ∧ True :=
        ⟨trivial, by rw [hn]; rfl, trivial, trivial, trivial⟩
      refine ⟨rfl, ?_, hnr, hms, ?_, ?_⟩
      · split_ifs with h2'
        · exact hvn
        · exact (h2' ⟨rfl, trivial, trivial, hms, hmo, hnr, hvn⟩).elim
      ·
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hvote.1
        have hsrc : o.src < st.nodes.length := by simpa [ho] using hvote.2
        have hme := (messageEnterOk_true_iff _ _ _ _ _).1 hmo.1
        simp only [ho, Option.get!_some] at hme
        have hsn' : (if st.nodes[o.src]!.isSome = true then
            some st.nodes[o.src]!.get!.second else none) =
            (match st.nodes[o.src]! with
              | some n => some n.second
              | none => none) := by
          cases st.nodes[o.src]! <;> rfl
        simp only [AbstractHotStuffView.CheckEntryProof, interpretEntryProof,
          hd, hvv, interpretNodeHelper, ho, Option.isSome_some,
          Option.get!_some, hid, hn, hsrc, hsn', true_and, hn',
          Option.map_some, ↓reduceIte]
        intro hne
        rw [if_pos hme.1]
        exact ⟨rfl, hme.2 (by simpa using hne)⟩
      · simp [AbstractHotStuffView.CommitReceiveTransitionOk, interpretCommit,
          hd]
  refine ⟨by rw [Option.isSome_map, hNV]; exact hiff, fun hs => ?_⟩
  rw [Option.isSome_map] at hs
  have hm := hiff.mp hs
  have hg := hgood hs
  obtain ⟨⟨val, ocert, proof⟩, rfl⟩ := Option.isSome_iff_exists.mp hs
  simp only [Option.map_some, Option.get!_some] at hg ⊢
  obtain ⟨-, hfresh, hshape, hloc⟩ := hg
  refine ⟨?_, hshape, ?_⟩
  · simp only [ProofBuilder.semiInterpretStateExtra]
    rw [query_nodesSendsFresh_iff]
    cases ocert <;> exact hfresh
  rintro ⟨hL, hC⟩
  have hloc' : AbstractHSViewChangeVote.CheckPrepareCertificateLocalizes ccheck
      pcertx := by
    intro c
    rw [← hcd, ← hpx]
    exact query_routed_localizes pcall0 crypto codec st qy id
      (.message msg sigs) h1 h3 hview _ epcertx (fun c' _ => hL c') c
  have hr := hloc ⟨hloc', fun p hp => hC p hp⟩
  obtain ⟨r1, r2, r3, -, r5⟩ := hr
  have hm' := hm
  obtain ⟨hd2, hvs, -⟩ := hm'
  obtain ⟨v, hd⟩ : ∃ v, codec.dec msg = some (.second v) := by
    rw [hdec2] at hd2; revert hd2
    cases codec.dec msg with
    | none => simp
    | some u => cases u <;> simp
  have hpc' : (interpretPrivateCall pcall0 codec).pcert'
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).extra.priv id msg sigs r.checkEarlierCertificate r.checkEntry =
      if ((applyCodec pcall0 codec).second.vote msg sigs).get!.pcert.isSome =
          true ∧
        (applyCodec pcall0 codec).second.Pcert' st.extra.second.priv id msg
          sigs ccheck r.checkEntry ∧
        (pcertx ((applyCodec pcall0 codec).second.vote msg
          sigs).get!.pcert.get!).isSome = true
      then some ((applyCodec pcall0 codec).second.vote msg sigs).get!.pcert.get!
      else none := by
    simp only [interpretPrivateCall, interpretAddPrepareCertificate,
      ProofBuilder.semiInterpretStateExtra, interpretExtra, interpretPrivate]
    rw [hcc0]
    simp only [hvs, true_and, hd]
    by_cases hc : ((applyCodec pcall0 codec).second.vote msg
          sigs).get!.pcert.isSome = true ∧
        (applyCodec pcall0 codec).second.Pcert' st.extra.second.priv id msg
          sigs ccheck r.checkEntry
    · by_cases hx : (pcertx ((applyCodec pcall0 codec).second.vote msg
          sigs).get!.pcert.get!).isSome = true
      · have hl'' : ∀ c, ccheck c () = pcertx c := hloc'
        simp [hc, hx, hl'']
      · have hl'' : ∀ c, ccheck c () = pcertx c := hloc'
        simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hx
        simp [hc, hx, hl'']
    · have : ¬ (((applyCodec pcall0 codec).second.vote msg
          sigs).get!.pcert.isSome = true ∧
        (applyCodec pcall0 codec).second.Pcert' st.extra.second.priv id msg
          sigs ccheck r.checkEntry ∧
        (pcertx ((applyCodec pcall0 codec).second.vote msg
          sigs).get!.pcert.get!).isSome = true) := fun h => hc ⟨h.1, h.2.1⟩
      simp only [hc, this, ↓reduceIte]
  have hvc : (interpretPrivateCall pcall0 codec).vcertx
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).extra.priv pcertx proof =
      (applyCodec pcall0 codec).second.vcertx st.extra.second.priv pcertx
        proof := rfl
  have hpcs : (ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st).extra.pcerts = st.extra.second.pcerts := rfl
  rw [hvc, hpc', hpcs]
  simp only [AbstractHSViewChangeVote.proxy, AbstractProtocol2Sum.state2]
    at r1 r2 r3 r5
  generalize (applyCodec pcall0 codec).second.vcertx st.extra.second.priv
    pcertx proof = pc at r1 r2 r3 r5 ⊢
  have hget : pc.get! = ocert := by
    cases ocert with
    | none =>
      simp only [Option.isSome_none] at r2
      exact Option.not_isSome_iff_eq_none.mp (by rw [← r2]; simp)
    | some c =>
      simp only [Option.isSome_some] at r2 r3
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp r2.symm
      rw [hx] at r3 ⊢
      simp only [Option.get!_some, forall_const] at r3
      rw [r3]
  refine ⟨r1, ?_, ?_⟩
  · rw [hget]; cases ocert <;> rfl
  · intro hsome
    cases ocert with
    | none => simp at hsome
    | some c =>
      have hpc : pc.get! = some c := hget
      have hmem := r5 (by rw [hpc]; rfl)
      rw [hpc] at hmem
      simp only [Option.get!_some, Option.map_some] at hmem ⊢
      generalize hP : ((applyCodec pcall0 codec).second.vote msg
        sigs).get!.pcert = P at hmem ⊢
      by_cases hc : P.isSome = true ∧
          (applyCodec pcall0 codec).second.Pcert' st.extra.second.priv id
            msg sigs ccheck r.checkEntry ∧ (pcertx P.get!).isSome = true
      · simp only [hc, and_self, ↓reduceIte] at hmem
        simp only [hc, and_self, ↓reduceIte, Option.isSome_some,
          Option.get!_some]
        refine ⟨hmem, ?_⟩
        rcases Finset.mem_union.mp hmem with h | h
        · exact (hC _ h).symm
        · rw [Finset.mem_singleton, Prod.mk.injEq] at h
          rw [h.1, h.2]
          exact Option.some_get! _ hc.2.2
      · simp only [hc, ↓reduceIte] at hmem
        simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
          false_and]
        exact ⟨hmem, (hC _ hmem).symm⟩

theorem reachable_query {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2))
    (_aparams : List (Option HotStuffViewAPI.Parameters)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (qy : Query)
    (h1 : Invar crypto codec st) :
    let apcall := interpretPrivateCall pcall0
    let spec1 := AbstractHotStuffRound.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
    let spec2 := AbstractHSViewChangeVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let qyp := AbstractProtocol2Sum.QueryOk
        (spec1.Qyp crypto (AbstractProtocol2Sum.codec1 codec) pcall0.first)
        (spec2.Qyp crypto (AbstractProtocol2Sum.codec2 codec) pcall0.second)
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec Invar qyp
      (AbstractHotStuffView.QueryValid (apcall codec) codec) interpretExtra
        interpretNode HotStuffViewImplementation.interface
      st id evt qy := by
  intro apcall spec1 spec2 qyp
  rintro ⟨-, hq⟩
  have hq0 := hq
  obtain ⟨h3, h4⟩ := hq
  simp only [spec1, spec2, AbstractHotStuffRound.spec,
    AbstractHSViewChangeVote.spec, ProofBuilder.Vertex.build,
    AbstractHotStuffRound.QueryValid, AbstractHSViewChangeVote.QueryValid]
    at h3 h4
  obtain ⟨h3, h3q⟩ := h3
  have h3' := h3
  have h4' := h4
  obtain ⟨-, -, hnodeR, hPsec, hPvoted, hPCsec, hCsec, hAny, -, -, -, -, -,
    hLP, hLPC, hLC, -⟩ := h3'
  obtain ⟨-, hnodeV, ⟨hcvl, hcvs⟩, hmono, -, -⟩ := h4'
  have hNI : NodesInvar st := h1.2.2.2.2.1
  have hok : st.extra.first.ctxok = true := h1.2.2.2.2.2.2.2.1.1
  have hl1 := AbstractProtocol2Sum.nodes1_spec st.nodes
  have hl2 := AbstractProtocol2Sum.nodes2_spec st.nodes
  simp only [AbstractHotStuffView.QueryValid]
  refine ⟨?_, ?_⟩
  swap
  ·
    simp only [AbstractHotStuffRound.LeaderQuiet] at h3q
    have hL : AbstractHotStuffRound.leader
        (AbstractProtocol2Sum.state1 st).extra.params
        (AbstractProtocol2Sum.state1 st).nodes.length =
        AbstractHotStuffView.leader (interpretExtra codec st).params
          st.nodes.length := by
      simp [AbstractHotStuffRound.leader, AbstractHotStuffView.leader,
        interpretExtra, AbstractProtocol2Sum.state1]
    rw [hL] at h3q
    simp only [AbstractHotStuffView.LeaderQuiet,
      ProofBuilder.semiInterpretStateExtra]
    rw [ProofBuilder.semiInterpretNodes_spec]
    rintro ⟨node, hnode⟩
    obtain ⟨n, hn, hid, rfl⟩ := (task_ast_honest codec st _ node).1 hnode
    have hv : AbstractHotStuffView.leader (interpretExtra codec st).params
        st.nodes.length < st.nodes.length ∧
        (st.nodes[AbstractHotStuffView.leader (interpretExtra codec st).params
          st.nodes.length]!).isSome = true :=
      ⟨hid, by rw [hn]; rfl⟩
    have hret : ¬ n.first.retired = true := by
      have := (nodesInvar_cvote st hNI _ hv).1
      rwa [hn] at this
    have hn1 : (AbstractProtocol2Sum.state1 st).nodes[AbstractHotStuffView.leader
        (interpretExtra codec st).params st.nodes.length]! = some n.first := by
      simp only [AbstractProtocol2Sum.state1, nodes1_getElem!, hn,
        Option.map_some]
    obtain ⟨hq1, hq2, hq3⟩ := h3q ⟨n.first, honestNode_iff_get!.2
      ⟨by simpa [AbstractProtocol2Sum.state1] using hid, by rw [hn1]; rfl,
        by rw [hn1]; rfl⟩, by simpa using hret⟩
    refine ⟨fun u msg sigs => ?_, fun hs u msg sigs => ?_,
      fun u id' msg sigs p hp => ?_⟩
    · simp only [apcall, interpretPrivateCall, interpretViewProof]
      split
      · exact hq1 _ _ _
      · rfl
    · simp only [apcall, interpretPrivateCall, interpretProposalProof]
      split
      · exact hq2 (by simpa [interpretExtra, AbstractProtocol2Sum.state1]
          using hs) _ _ _
      · rfl
    · simp only [apcall, interpretPrivateCall, interpretProposalProof] at hp
      split at hp
      · simpa [interpretExtra, AbstractProtocol2Sum.state1] using hq3 _ _ _ _ _ hp
      · exact absurd hp (by simp)
  simp only [AbstractHotStuffView.QueryValidHelper]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro node hnode
    obtain ⟨n, hn, hid, rfl⟩ := (task_ast_honest codec st id node).1 hnode
    have hv : id < st.nodes.length ∧ st.nodes[id]!.isSome = true :=
      ⟨hid, by rw [hn]; rfl⟩
    have hn1 : (AbstractProtocol2Sum.state1 st).nodes[id]! = some n.first := by
      simp only [AbstractProtocol2Sum.state1, nodes1_getElem!, hn,
        Option.map_some]
    have hn2 : (AbstractProtocol2Sum.state2 st).nodes[id]! = some n.second :=
      by simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
        Option.map_some]
    have hhon1 : HonestNode (AbstractProtocol2Sum.state1 st).nodes id
        n.first := honestNode_iff_get!.2
      ⟨by simpa [AbstractProtocol2Sum.state1] using hid, by rw [hn1]; rfl,
        by rw [hn1]; rfl⟩
    have hhon2 : HonestNode (AbstractProtocol2Sum.state2 st).nodes id
        n.second := honestNode_iff_get!.2
      ⟨by simpa [AbstractProtocol2Sum.state2] using hid, by rw [hn2]; rfl,
        by rw [hn2]; rfl⟩
    obtain ⟨-, -, -, -, hNC, hNP, -, -, -, -, -, -, hNEV, hNVT, _hNPCS⟩ :=
      hnodeR n.first hhon1
    obtain ⟨hNEVv, -, -, hto, -⟩ := hnodeV n.second hhon2
    have hret : ¬ n.first.retired = true := by
      have := (nodesInvar_cvote st hNI id hv).1
      rwa [hn] at this
    obtain ⟨hNP1, hNP2⟩ := hNP ⟨hok, hret⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      intro r
      have hR := hNC ⟨hok, hret⟩ r.unseal_
      have hcor := commit_receive_transition_correspondence pcall0 crypto
        codec [] st id evt qy r.unseal_ h1 hv hq0
      simp only [hn, Option.get!_some] at hcor
      simp only [AbstractHotStuffRound.proxy_old,
        AbstractHotStuffRound.summarize] at hR
      have e1 : AbstractHotStuffRound.computeCommitSend
          (AbstractProtocol2Sum.state1 st).nodes = computeCommitSend st.nodes :=
        (commit_send_bridge_invar st hNI).2.1
      have e2 : (AbstractProtocol2Sum.state1 st).nodes.length =
          st.nodes.length := by
        simp [AbstractProtocol2Sum.state1]
      rw [e1, e2] at hR
      obtain ⟨hR1, hR2⟩ := hR
      refine ⟨hR1.trans hcor.symm, fun hs => ?_⟩
      obtain ⟨-, -, a, b, c, d⟩ := hR2 hs
      exact ⟨a, b, c, d⟩
    ·
      intro r hs
      simp only [ProofBuilder.semiInterpretStateExtra,
        prepare_send_bridge codec st hNI]
      exact (hNP1 r.unseal_).2 hs
    ·
      intro r hs
      simp only [ProofBuilder.semiInterpretStateExtra,
        precommit_send_bridge codec st hNI]
      exact (hNP2 r.unseal_).2 hs
    ·
      exact hto
    · exact view_nowEnterView_ok _ crypto _ _ id evt n.first _ _ _ n.second
        codec qy hNEV hNEVv
    · exact view_nowProposal_ok _ crypto _ id evt n.first codec qy hNVT
    · exact view_nowProposal_exact _ crypto _ id evt n.first codec qy hNVT
        _ _ (fun u msg sigs pay h => by
          change interpretProposalProof codec (applyCodec pcall0 codec) u _ id
            msg sigs = some pay at h
          unfold interpretProposalProof at h
          split at h
          · exact h
          · simp at h)
    · exact reachable_query_sendable_new_view pcall0 crypto codec st id evt qy
        n h1 hn hid h3 h4
    ·
      intro r hrec
      cases evt with
      | interrupt => exact hrec.elim
      | timeout t => exact hrec.elim
      | message msg sigs =>
      obtain ⟨-, -, hlock, -, hpre, -⟩ := hrec
      refine (hNP2 r.unseal_).1 ⟨hok, ?_⟩
      have hheld : n.first.pccert.isSome = false := by
        simpa [AbstractHotStuffView.proxy, interpretNodeHelper] using hlock
      simp only [AbstractHotStuffView.proxy,
        ProofBuilder.semiInterpretStateExtra, interpretExtra,
        apcall, interpretPrivateCall, interpretPrecommit, interpretPrivate] at hpre
      revert hpre
      cases hd : codec.dec msg with
      | none => simp
      | some u =>
        cases u with
        | second w => simp
        | first b =>
          cases hph : (applyCodec pcall0 codec).first.pcphase
              (HotStuffRoundAPI.checkViewProof r.unseal_) st.extra.first.priv
              id msg sigs with
          | noop => simp
          | commit cert val =>
            intro hpre
            have hv' : AbstractHotStuffRound.computePrecommitSend
                (AbstractProtocol2Sum.nodes1 st.nodes) = some val := by
              by_contra hne
              simp [hne] at hpre
            simp only [AbstractHotStuffRound.PhaseReceiveOk]
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
                SumCodec2.decode1, hd]
            · show (AbstractHotStuffRound.computePrecommitSend
                (AbstractProtocol2Sum.nodes1 st.nodes)).isSome = true
              rw [hv']; rfl
            · simp [hheld]
            · show (match (applyCodec pcall0 codec).first.pcphase
                  (HotStuffRoundAPI.checkViewProof r.unseal_)
                  st.extra.first.priv id msg sigs with
                | .commit _ val => val = (AbstractHotStuffRound.computePrecommitSend
                    (AbstractProtocol2Sum.nodes1 st.nodes)).get!
                | .noop => False)
              rw [hph, hv']; rfl
    ·
      intro r hrec
      cases evt with
      | interrupt => exact hrec.elim
      | timeout t => exact hrec.elim
      | message msg sigs =>
      obtain ⟨-, -, hpc, -, hpre, -⟩ := hrec
      refine (hNP1 r.unseal_).1 ⟨hok, ?_⟩
      have hheld : n.first.pcert.isSome = false := by
        simpa [AbstractHotStuffView.proxy, interpretNodeHelper] using hpc
      simp only [AbstractHotStuffView.proxy,
        ProofBuilder.semiInterpretStateExtra, interpretExtra,
        apcall, interpretPrivateCall, interpretPrepare, interpretPrivate] at hpre
      revert hpre
      cases hd : codec.dec msg with
      | none => simp
      | some u =>
        cases u with
        | second w => simp
        | first b =>
          cases hph : (applyCodec pcall0 codec).first.pphase
              (HotStuffRoundAPI.checkViewProof r.unseal_) st.extra.first.priv
              id msg sigs with
          | noop => simp
          | commit cert val =>
            intro hpre
            have hv' : AbstractHotStuffRound.computePrepareSend
                (AbstractProtocol2Sum.nodes1 st.nodes) = some val := by
              by_contra hne
              simp [hne] at hpre
            simp only [AbstractHotStuffRound.PhaseReceiveOk]
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
                SumCodec2.decode1, hd]
            · show (AbstractHotStuffRound.computePrepareSend
                (AbstractProtocol2Sum.nodes1 st.nodes)).isSome = true
              rw [hv']; rfl
            · simp [hheld]
            · show (match (applyCodec pcall0 codec).first.pphase
                  (HotStuffRoundAPI.checkViewProof r.unseal_)
                  st.extra.first.priv id msg sigs with
                | .commit _ val => val = (AbstractHotStuffRound.computePrepareSend
                    (AbstractProtocol2Sum.nodes1 st.nodes)).get!
                | .noop => False)
              rw [hph, hv']; rfl
    ·
      refine ⟨view_nowEnterView_complete pcall0 crypto codec st id evt qy n
        hNEV, view_nowEnterView_exact pcall0 crypto codec st id evt qy n hn hid
        hNEV hNEVv, ?_⟩
      intro r hs
      obtain ⟨hph, hvp, _hpcc⟩ := _hNPCS ⟨hok, hret⟩ r.unseal_ hs
      obtain ⟨hs1, -, hv1, -, -⟩ := (hNP2 r.unseal_).2 hs
      cases evt with
      | interrupt => exact hph.elim
      | timeout t => exact hph.elim
      | message msg sigs =>
      obtain ⟨hdec, hvs, hheld, hpm⟩ := hph
      right; right; right
      have hd1 : ∃ b, codec.dec msg = some (.first b) := by
        revert hdec
        cases hd : codec.dec msg with
        | none => simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
            SumCodec2.decode1, hd]
        | some u =>
          cases u with
          | first b => intro _; exact ⟨b, rfl⟩
          | second w => simp [AbstractProtocol2Sum.codec1,
              AbstractProtocol2Sum.decode1, SumCodec2.decode1, hd]
      obtain ⟨b, hd⟩ := hd1
      refine ⟨?_, ?_, ?_, ?_⟩
      ·
        revert hpm
        change (match (applyCodec pcall0 codec).first.pcphase
            (HotStuffRoundAPI.checkViewProof r.unseal_) st.extra.first.priv id
            msg sigs with
          | .commit _ val => val = (AbstractHotStuffRound.computePrecommitSend
              (AbstractProtocol2Sum.nodes1 st.nodes)).get!
          | .noop => False) → _
        cases hph : (applyCodec pcall0 codec).first.pcphase
            (HotStuffRoundAPI.checkViewProof r.unseal_) st.extra.first.priv id
            msg sigs with
        | noop => simp
        | commit cert val =>
          intro hval
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hvs
          simp only [AbstractHotStuffView.PrecommitReceiveTransitionOk,
            AbstractHotStuffView.proxy, ProofBuilder.semiInterpretStateExtra,
            interpretExtra, apcall, interpretPrivateCall, interpretPrecommit,
            interpretPrivate, interpretNodeHelper, hd, hph]
          have hX : AbstractHotStuffRound.computePrecommitSend
              (AbstractProtocol2Sum.nodes1 st.nodes) = some v := hv
          simp only [hX, Option.get!_some] at hval
          subst hval
          have hpn : n.first.pccert = none := by
            cases h : n.first.pccert with
            | none => rfl
            | some p => simp [h] at hheld
          have hs1' : st.extra.first.send.isSome = true := hs1
          simp [AbstractHotStuffView.summarize, precommit_send_bridge codec st hNI,
            hX, hpn, hs1']
      ·
        intro ce ec hNV
        simp [AbstractHotStuffView.NewViewReceiveTransitionOk, apcall,
          interpretPrivateCall_nvrecv, interpretEnterNewView, hd] at hNV
      ·
        cases hvn1 : n.first.vproof with
        | some p => left; simp [interpretNodeHelper, hvn1]
        | none =>
          right
          intro stopped
          have hM := view_messageViewProof_round pcall0 crypto codec st id n
            r.unseal_ stopped msg sigs hvn1
          have hk := hvp stopped
          change (AbstractHotStuffView.messageViewProof
              (interpretPrivateCall pcall0 codec) r.unseal_ stopped
              (interpretPrivate st) id msg sigs).isSome = true
          rw [hM, Option.isSome_map]
          exact hk
      ·
        obtain ⟨-, hsv, hv1', -, -⟩ := (hNP2 r.unseal_).2 hs
        have hX : AbstractHotStuffRound.computePrecommitSend
            (AbstractProtocol2Sum.nodes1 st.nodes) =
            some st.extra.first.send.get!.1 := by
          rw [hsv] at hv1'; exact hv1'
        have hcv : ∃ cert val, (applyCodec pcall0 codec).first.pcphase
            (HotStuffRoundAPI.checkViewProof r.unseal_) st.extra.first.priv id
            msg sigs = .commit cert val ∧ val = st.extra.first.send.get!.1 := by
          revert hpm
          change (match (applyCodec pcall0 codec).first.pcphase
              (HotStuffRoundAPI.checkViewProof r.unseal_) st.extra.first.priv id
              msg sigs with
            | .commit _ val => val = (AbstractHotStuffRound.computePrecommitSend
                (AbstractProtocol2Sum.nodes1 st.nodes)).get!
            | .noop => False) → _
          cases (applyCodec pcall0 codec).first.pcphase
              (HotStuffRoundAPI.checkViewProof r.unseal_) st.extra.first.priv id
              msg sigs with
          | noop => simp
          | commit cert val =>
            intro hval
            rw [hX, Option.get!_some] at hval
            exact ⟨cert, val, rfl, hval⟩
        obtain ⟨cert, val, hph, hval⟩ := hcv
        have hpc2 : (applyCodec pcall0 codec).first.pccertx st.extra.first.priv
            { (AbstractHotStuffRound.phaseCert
                (applyCodec pcall0 codec).first.pcphase r.unseal_
                st.extra.first.priv id (.message msg sigs)).1 with
              view := st.extra.first.params.view } =
            some (AbstractHotStuffRound.computePrecommitSend
              (AbstractProtocol2Sum.nodes1 st.nodes)).get! := _hpcc
        simp only [AbstractHotStuffRound.phaseCert, hph, hX,
          Option.get!_some] at hpc2
        subst hval
        simp only [AbstractHotStuffView.proxy, ProofBuilder.semiInterpretStateExtra,
          interpretExtra, apcall, interpretPrivateCall, interpretPrecommit,
          interpretCheckCurrentPrecommitCertificate, interpretPrivate, hd, hph]
        simp [hX, AbstractHotStuffView.setCertificateView]
        first | exact hpc2 | exact ⟨hpc2, rfl⟩
  ·
    intro r epcertx vproof
    dsimp only
    intro hl
    have hrouted : ∀ cert, HotStuffViewImplementation.routedCheck qy
        r.checkEarlierCertificate cert () =
        AbstractHotStuffView.privateCertificateValue
          (interpretPrivateCall pcall0 codec) epcertx (interpretPrivate st)
          st.extra.first.params.view cert := by
      intro cert
      exact query_routed_localizes pcall0 crypto codec st qy id evt h1 h3
        h4.1 _ epcertx (fun c _ => hl c) cert
    obtain ⟨e1, e2⟩ := hcvl _ _ vproof hrouted
    simp only [HotStuffViewImplementation.interface,
      HotStuffViewImplementation.checkViewChangeCertificate,
      ProofBuilder.semiInterpretStateExtra, interpretExtra]
    simp only [AbstractProtocol2Sum.state2] at e1 e2
    generalize qy.second.checkReceivedMessage _ vproof () = res at e1 e2 ⊢
    exact query_localizes_core _ _ res e1 e2
  · intro vproof pcertx
    dsimp only
    intro hs
    exact (query_nodesSendsFresh_iff codec st _).mpr (hcvs vproof pcertx hs)
  ·
    intro cert
    refine ⟨?_, fun hs => ?_⟩
    · show qy.first.checkCertificate cert () = _
      rw [hAny cert, hLP cert, hLPC cert, hLC cert]
      simp only [AbstractHotStuffView.anyCertx, query_firstSome_eq]
      rfl
    · exact round_checkCertificate_secure st.extra.first qy.first _ _ _ hAny
        hPsec hPCsec hCsec hok cert hs
  ·
    intro cert
    refine ⟨hLC cert, fun hs => ?_⟩
    obtain ⟨e1, e2⟩ := hCsec cert hs
    obtain ⟨e3, e4⟩ := e2 hok
    refine ⟨e1, e3, ?_⟩
    simp only [ProofBuilder.semiInterpretStateExtra,
      commit_send_bridge_abs codec st hNI]
    exact e4
  ·
    refine ⟨fun cert hs => ?_, fun cert hs => ?_⟩
    · simp only [ProofBuilder.semiInterpretStateExtra,
        prepare_send_bridge codec st hNI]
      have hs' : (qy.first.checkPrepareCertificate cert ()).isSome = true := by
        rw [hLP cert]; exact hs
      have := hPvoted cert hs' hok
      rw [hLP cert] at this
      exact this
    · simp only [ProofBuilder.semiInterpretStateExtra,
        precommit_send_bridge codec st hNI]
      have hs' : (qy.first.checkPrecommitCertificate cert ()).isSome = true :=
        by rw [hLPC cert]; exact hs
      have := ((hPCsec cert hs').2 hok).2
      rw [hLPC cert] at this
      exact this
  · intro e e' priv vproof hm
    exact hmono e e' priv.extra.second.priv vproof hm
  · intro u u' priv i msg sigs hu
    have : u = u' := by funext vp; (first | funext x | ext x : 2); cases x; exact hu vp
    rw [this]
  · intro c c' priv i msg sigs hc
    have : c = c' := by funext vp; (first | funext x | ext x : 2); cases x; exact hc vp
    rw [this]

theorem reads_eq_of_equivalence (r r' : HotStuffViewAPI.Reads)
    (h : AbstractHotStuffView.ReadsEquivalence r r') : r = r' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases r; cases r'
  simp only at h1 h2 h3 h4 h5 h6 h7
  congr 1
  · funext p; (first | funext u | ext u : 2); exact h1 p
  · funext p; (first | funext u | ext u : 2); exact h2 p
  · funext u; exact h3
  · funext c; (first | funext u | ext u : 2); exact h4 c
  · (first | funext u | ext u : 2); exact h5
  · funext u; exact h6
  · funext p; exact h7 p

theorem readsEquivalence_refl (r : HotStuffViewAPI.Reads) :
    AbstractHotStuffView.ReadsEquivalence r r :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩

theorem av_queryEquivalence_iff_eq (q q' : HotStuffViewAPI.Query) :
    AbstractHotStuffView.QueryEquivalence q q' ↔ q = q' := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' : ∀ r, _ := fun r => h1 r r (readsEquivalence_refl r)
    cases q; cases q'
    simp only at h1' h2 h3 h4
    congr 1
    · funext r; exact (h1' r).1
    · funext r; exact (h1' r).2.1
    · funext r; exact (h1' r).2.2.1
    · funext r; exact (h1' r).2.2.2.1
    · funext r pf; (first | funext u | ext u : 2); exact (h1' r).2.2.2.2.1 pf
    · funext c; (first | funext u | ext u : 2); exact h2 c
    · funext c; (first | funext u | ext u : 2); exact h3 c
    · funext r; exact (h1' r).2.2.2.2.2.1
    · funext r; exact (h1' r).2.2.2.2.2.2
    · (first | funext u | ext u : 2); exact h4
  · rintro rfl
    refine ⟨fun r r' hr => ?_, fun _ => rfl, fun _ => rfl, rfl⟩
    rw [reads_eq_of_equivalence r r' hr]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem av_contextEquivalence_eq (ctx ctx' : HotStuffViewAPI.Context)
    (h : AbstractHotStuffView.ContextEquivalence ctx ctx') : ctx = ctx' := by
  obtain ⟨h1, h2⟩ := h
  have e := reads_eq_of_equivalence _ _ h2
  cases ctx; cases ctx'
  simp only at h1 e
  subst e
  congr 1
  funext u; exact h1

theorem vc_queryEquivalence_eq (q q' : HSViewChangeVoteAPI.Query)
    (h : AbstractHSViewChangeVote.QueryEquivalence q q') : q = q' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases q; cases q'
  simp only at h1 h2 h3 h4 h5 h6 h7
  congr 1
  · funext u; exact h1
  · funext u; exact h3
  · (first | funext u | ext u : 2); exact h2
  · funext u; exact h6
  · funext c v; (first | funext u | ext u : 2); exact h5 c c v v ⟨fun _ => rfl, fun _ => rfl⟩
  · funext c pf; (first | funext u | ext u : 2); exact h7 c c (fun _ => rfl) pf
  · funext c v; (first | funext u | ext u : 2); exact h4 c c v v ⟨fun _ => rfl, fun _ => rfl⟩

theorem join_queryEquivalence_eq (qy qy' : Query)
    (h : AbstractProtocol2Sum.Equivalence
      AbstractHotStuffRound.QueryEquivalence
      AbstractHSViewChangeVote.QueryEquivalence qy qy') : qy = qy' := by
  obtain ⟨h1, h2⟩ := h
  cases qy; cases qy'
  simp only at h1 h2
  rw [HotStuffRoundRestriction.round_queryEquivalence_eq _ _ h1,
    vc_queryEquivalence_eq _ _ h2]

theorem join_contextEquivalence_refl (ctx : Context) :
    AbstractProtocol2Sum.Equivalence
      (fun c c' : HotStuffRoundAPI.Context => c = c')
      (fun c c' : HSViewChangeVoteAPI.Context => c = c') ctx ctx :=
  ⟨rfl, rfl⟩

theorem abs_nextNodes_getElem!
    {ExtraState ExtraTransition Node Context Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (st : ProofBuilder.AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) (i : Nat) :
    (ProofBuilder.nextNodes nextNode st tr)[i]! =
      (st.nodes[i]!).map (nextNode st tr i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_pos _ i hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_neg _ i hi]
    rfl

theorem transition1_restricted {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h2 : QueryValidity args) :
    AbstractProtocol2Sum.transition1 args.codec args.ctx0 args.st
      (restrictedTransition args) =
      transition1 args.crypto args.codec args.tr args.ctx0 args.qy := by
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp [AbstractProtocol2Sum.transition1,
      AbstractProtocol2Sum.wrapTransition, restrictedTransition,
      AbstractProtocol2Sum.lockstep1, ProofBuilder.restrictTransition,
      transition1, base1, hb]
  by_cases hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    rw [task_t1_local args dest ctx l hb q hq hv args.ctx0]
    simp [transition1, base1, hb, hq]
  · rw [task_t1_none args dest ctx l hb hv h2 args.ctx0]
    have hqn : args.qy = none := by
      have := h2.1; rw [hb] at this
      cases hq : args.qy with
      | none => rfl
      | some q => rw [hq] at this; exact absurd (this.mpr rfl) hv
    simp [transition1, base1, hb, hqn]

theorem child_context_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args) :
    AbstractHotStuffRound.HonestContextStep
      (AbstractProtocol2Sum.state1 args.st)
      (AbstractProtocol2Sum.transition1 args.codec args.ctx0 args.st
        (restrictedTransition args)) := by
  unfold AbstractHotStuffRound.HonestContextStep
    AbstractHotStuffRound.ContextStep
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp [AbstractProtocol2Sum.transition1,
      AbstractProtocol2Sum.wrapTransition, restrictedTransition,
      AbstractProtocol2Sum.lockstep1, ProofBuilder.restrictTransition, hb]
  by_cases hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    rw [task_t1_local args dest ctx l hb q hq hv args.ctx0]
    obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
      (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l))
          q ctx) l
    rw [e1]
    intro _
    obtain ⟨hevce, -, -, -⟩ :=
      context_ok_persists args h1 h2 hctx dest ctx l hb hv
    refine ⟨hevce, fun node hn1 => ?_⟩
    obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn1
    have hr := (nodesInvar_cvote args.st h1.2.2.2.2.1 dest hv).1
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
    have e : (AbstractProtocol2Sum.state1 args.st).nodes[dest]!.get! =
        n.first := by
      simp only [AbstractProtocol2Sum.state1, nodes1_getElem!, hn,
        Option.map_some, Option.get!_some]
    rw [hn] at hr
    simp only [Option.get!_some] at hr
    rw [e]
    simp [AbstractHotStuffRound.RetireOk, HotStuffViewImplementation.context,
      RuntimeLibrary.futureFalse, hr]
  · rw [task_t1_none args dest ctx l hb hv h2 args.ctx0]
    obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest args.ctx0 l
    rw [e1]
    intro hn
    exfalso
    apply hv
    obtain ⟨hv1, hv2⟩ := honestNode_iff_guard.1 hn
    refine ⟨by simpa [AbstractProtocol2Sum.state1] using hv1, ?_⟩
    simp only [AbstractProtocol2Sum.state1, nodes1_getElem!,
      Option.isSome_map] at hv2
    exact hv2

theorem vc_context_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args) : AbstractHSViewChangeVote.ContextStep
      (AbstractProtocol2Sum.state2 args.st)
      (AbstractProtocol2Sum.transition2 args.codec args.ctx0 args.st
        (restrictedTransition args)) := by
  unfold AbstractHSViewChangeVote.ContextStep
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp [AbstractProtocol2Sum.transition2,
      AbstractProtocol2Sum.wrapTransition, restrictedTransition,
      AbstractProtocol2Sum.lockstep2, ProofBuilder.restrictTransition, hb]
  by_cases hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    obtain ⟨-, -, hvc, -⟩ :=
      context_ok_persists args h1 h2 hctx dest ctx l hb hv
    have hT2 : (transition2 args.crypto args.codec args.tr args.ctx0
        args.qy).base = AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest
          (HotStuffViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ dest ctx l)) q ctx) l) := by
      simp only [transition2, hb, hq]
    rw [hT2] at hvc
    rw [task_t2_local args dest ctx l hb q hq hv args.ctx0]
    generalize HotStuffViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
        ctx = C at hvc ⊢
    obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest C l
    rw [e2] at hvc ⊢
    exact fun _ => (task_viewChangeValidContext_nodes2 _ _).mp hvc
  · rw [task_t2_none args dest ctx l hb hv h2 args.ctx0]
    obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest args.ctx0 l
    rw [e2]
    rintro ⟨node, hn⟩
    exfalso
    apply hv
    obtain ⟨hv1, hv2⟩ := honestNode_iff_guard.1 ⟨node, hn⟩
    refine ⟨by simpa [AbstractProtocol2Sum.state2] using hv1, ?_⟩
    simp only [AbstractProtocol2Sum.state2, nodes2_getElem!,
      Option.isSome_map] at hv2
    exact hv2

theorem fair_tick {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (task : ProofBuilder.AbstractTask Task) :
    ProofBuilder.Fair (AbstractProtocol2Sum.And
        (AbstractHotStuffRound.spec (Private := P1) (Message := M1)
            (Nonce := Nonce)).Tickp
        (AbstractHSViewChangeVote.spec (Private := P2) (Message := M2)
            (Nonce := Nonce)).Tickp)
      (Fair args.pcall0 args.crypto args.codec args.ctx0) task args.st
      (restrictedTransition args) ↔
    ProofBuilder.Fair TickOk (Fair args.pcall0 args.crypto args.codec args.ctx0)
      task args.st (restrictedTransition args) := by
  cases task with
  | stabilizeF => exact Iff.rfl
  | tickF =>
    simp only [ProofBuilder.Fair, AbstractHotStuffRound.spec,
      AbstractHSViewChangeVote.spec, ProofBuilder.Vertex.build, tickOk_and]
  | extraF t => exact Iff.rfl

theorem reachable_task_top {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (atask : AbstractHotStuffView.Task) :
    let apcall := interpretPrivateCall args.pcall0
    let spec1 := AbstractHotStuffRound.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
    let spec2 := AbstractHSViewChangeVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let ctx0 : Context := { first := spec1.ctx0, second := spec2.ctx0 }
    let tickp := AbstractProtocol2Sum.And spec1.Tickp spec2.Tickp
    let qyp := AbstractProtocol2Sum.QueryOk
        (spec1.Qyp args.crypto (AbstractProtocol2Sum.codec1 args.codec)
        args.pcall0.first)
        (spec2.Qyp args.crypto (AbstractProtocol2Sum.codec2 args.codec)
        args.pcall0.second)
    let extra' := AbstractProtocol2Sum.extra args.codec ctx0
        (spec1.extra' args.crypto
            (AbstractProtocol2Sum.codec1 args.codec) args.pcall0.first)
          (spec2.extra' args.crypto
            (AbstractProtocol2Sum.codec2 args.codec) args.pcall0.second)
    let node' := AbstractProtocol2Sum.node args.codec ctx0
          (spec1.node' args.crypto
            (AbstractProtocol2Sum.codec1 args.codec) args.pcall0.first)
          (spec2.node' args.crypto
            (AbstractProtocol2Sum.codec2 args.codec) args.pcall0.second)
    let fair := AbstractProtocol2Sum.Fair args.codec ctx0
          (spec1.Fair args.crypto
            (AbstractProtocol2Sum.codec1 args.codec) args.pcall0.first)
          (spec2.Fair args.crypto
            (AbstractProtocol2Sum.codec2 args.codec) args.pcall0.second)
    args.ctx0 = ctx0
    →
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      args.crypto args.codec
      args.ctx0 HotStuffViewImplementation.context Invar Orders.Nat_
        interpretExtra interpretNode
      (interpretTransition args.pcall0 args.cparams) measure_ extra'
        node' tickp qyp fair
      (AbstractHotStuffView.Fair (apcall args.codec) args.crypto args.codec)
        (AbstractHotStuffView.ContextStep (apcall args.codec)) atask args.st
        args.tr args.qy := by
  intro apcall spec1 spec2 ctx0 tickp qyp extra' node' fair hctx
  simp only [ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt]
  rintro ⟨hinv, hqv, hcs⟩
  have hqv' : QueryValidity args := hqv
  have hS := (simplify_next args hqv').2
  have hR := reachable_task args atask hinv hqv'
    (reachable_invar_next args hinv hqv' hcs (roundEngagedNew_holds args)) hcs (commitLeftMayVote_holds args)
  simp only [spec1, spec2, ctx0] at hctx
  simp only [extra', node', tickp, fair, spec1, spec2, ctx0, ← hctx] at hS ⊢
  rw [hS]
  generalize measure_ args.codec atask args.st = M at hR ⊢
  generalize measure_ args.codec atask (next args) = M' at hR ⊢
  obtain ⟨amu, ctask⟩ := M
  obtain ⟨amu', ctask'⟩ := M'
  simp only at hR ⊢
  rw [← fair_tick args] at hR
  exact hR

theorem traversal {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2))
    (aparams : List (Option HotStuffViewAPI.Parameters)) :
    Traverses pcall0 crypto codec aparams := by
  unfold Traverses ProofBuilder.TransparentSemiReducedConditions
  refine ⟨Orders.nat_spec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun st tr qy ⟨hinv, hqv, hcs⟩ =>
      let args : NextArgs M1 M2 P1 P2 Nonce :=
        ⟨crypto, ProofBuilder.mapParams HotStuffViewImplementation.pp aparams,
          codec,
          (AbstractProtocol2Sum.spec (NN := Nonce)
            (AbstractHotStuffRound.spec (Private := P1) (Message := M1))
            (AbstractHSViewChangeVote.spec (Private := P2)
              (Message := M2))).ctx0,
          pcall0, st, tr, qy⟩
      ⟨child_context_step args hinv hqv hcs,
        vc_context_step args hinv hqv hcs⟩⟩
  · refine ⟨fun x y => ?_, fun x y z => ?_⟩
    · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build,
        av_queryEquivalence_iff_eq]
      exact eq_comm
    · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build,
        av_queryEquivalence_iff_eq]
      rintro ⟨rfl, rfl⟩; rfl
  · intro evt ctx qy qy' h
    rw [join_queryEquivalence_eq qy qy' h]
    exact join_contextEquivalence_refl _
  · intro evt qy qy' h
    show AbstractHotStuffView.QueryEquivalence _ _
    rw [join_queryEquivalence_eq qy qy' h, av_queryEquivalence_iff_eq]
  · rintro evt qy ctx ctx' ⟨-, h⟩
    rw [av_contextEquivalence_eq ctx ctx' h]
    exact join_contextEquivalence_refl _
  · intro st id evt qy qy' h
    have h' : qy = qy' := (av_queryEquivalence_iff_eq qy qy').mp h
    rw [h']
  · intro st
    exact reachable_state pcall0 crypto codec aparams st
  · intro st id evt qy h
    exact reachable_query pcall0 crypto codec aparams st id evt qy h.1 h
  · intro st tr qy
    rintro ⟨hinv, hqv, hcs⟩
    let args : NextArgs M1 M2 P1 P2 Nonce :=
      ⟨crypto, ProofBuilder.mapParams HotStuffViewImplementation.pp aparams,
        codec,
        (AbstractProtocol2Sum.spec (NN := Nonce)
          (AbstractHotStuffRound.spec (Private := P1) (Message := M1))
          (AbstractHSViewChangeVote.spec (Private := P2)
            (Message := M2))).ctx0,
        pcall0, st, tr, qy⟩
    have hqv' : QueryValidity args := hqv
    have hS := (simplify_next args hqv').2
    intro brtr rtr ast atr st'
    have hst' : st' = next args := hS
    rw [hst']
    have hcs' : ContextStepArgs args := hcs
    refine ⟨reachable_invar_next args hinv hqv' hcs' (roundEngagedNew_holds args), ?_⟩
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => exact reachable_global_nextExtra args hinv trivial
    | local_ dest ctx l =>
      have hE := reachable_node_nextExtra args hinv hqv'
          (reachable_invar_next args hinv hqv' hcs' (roundEngagedNew_holds args)) trivial hcs' (commitLeftMayVote_holds args)
          (engagedEntered_of_kept args (roundEngagedNew_holds args))
      simp only [args] at hE
      change interpretExtra codec (next args) =
        AbstractHotStuffView.nextBase ((interpretPrivateCall pcall0) codec)
          crypto codec ast atr
      simp only [AbstractHotStuffView.nextBase_old, atr]
      split_ifs with hd
      · exact hE hd
      · have hd' :
            ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) := by
          simpa only [ast, ProofBuilder.semiInterpretStateExtra, refinement,
            ProofBuilder.semiInterpretNodes_spec, semiInterpretNodes_getElem!,
            Option.isSome_map] using hd
        have hN : next args = st := by
          simp only [next, nextNodes, nextExtra, args, hd', ↓reduceIte]
          simp
        rw [hN]
        rfl
  · intro st tr qy id h
    obtain ⟨hinv, hqv, hid1, hid2, hcs⟩ := h
    have hn : st.nodes[id]!.get hid2 = st.nodes[id]!.get! := by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hid2
      simp only [hx, Option.get_some, Option.get!_some]
    dsimp only
    rw [hn]
    let args : NextArgs M1 M2 P1 P2 Nonce :=
      ⟨crypto, ProofBuilder.mapParams HotStuffViewImplementation.pp aparams,
        codec,
        (AbstractProtocol2Sum.spec (NN := Nonce)
          (AbstractHotStuffRound.spec (Private := P1) (Message := M1))
          (AbstractHSViewChangeVote.spec (Private := P2)
            (Message := M2))).ctx0,
        pcall0, st, tr, qy⟩
    have hqv' : QueryValidity args := hqv
    have hS := (simplify_next args hqv').2
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => rfl
    | local_ d c l =>
      have hcs' : ContextStepArgs args := hcs
      have hR :=
          reachable_node_next_local args id hinv ⟨hid1, hid2⟩ hqv' trivial hcs'
      generalize hst' : ProofBuilder.next _ _ _ st _ = st' at hS ⊢
      have hnodes : st'.nodes = ProofBuilder.nextNodes
            ((AbstractProtocol2Sum.spec (NN := Nonce)
                AbstractHotStuffRound.spec
                AbstractHSViewChangeVote.spec).node' crypto codec pcall0) st
          ⟨ProofBuilder.restrictTransition HotStuffViewImplementation.context
            crypto codec args.ctx0 qy (.local_ d c l), abs⟩ := by
        rw [← hst']
        simp only [ProofBuilder.next]
        rfl
      have hx : st'.nodes[id]!.get! =
            ((AbstractProtocol2Sum.spec (NN := Nonce)
              AbstractHotStuffRound.spec
              AbstractHSViewChangeVote.spec).node'
              crypto codec pcall0) st
          ⟨ProofBuilder.restrictTransition HotStuffViewImplementation.context
            crypto codec args.ctx0 qy (.local_ d c l), abs⟩ id
            st.nodes[id]!.get! := by
        rw [hnodes, abs_nextNodes_getElem!]
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hid2
        simp only [hx, Option.map_some, Option.get!_some]
      rw [← hx, hS]
      exact hR
  · intro atask st tr qy
    exact reachable_task_top ⟨crypto, _, codec, _, pcall0, st, tr, qy⟩ atask rfl

noncomputable def proof {M1 M2 P1 P2 Nonce : Type} : ProofBuilder.Edge Nonce Nat
    (sig (PrePrivateCall M1 M2 P1 P2) P1 P2 (Message M1 M2))
    (AbstractHotStuffView.sig
      (Codec.Bytes (Message M1 M2) → AbstractHotStuffView.PrivateCall
        (Private P1 P2)) (Private P1 P2) (Message M1 M2)) :=
  let spec1 := @AbstractHotStuffRound.spec P1 M1 Nonce
  let spec2 := @AbstractHSViewChangeVote.spec P2 M2 Nonce
  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.Agree
            (fun p : HotStuffRoundAPI.Parameters => p.toPublicParameters))
          (ProofBuilder.Params.Agree
            (fun p : HSViewChangeVoteAPI.Parameters => p.toPublicParameters)),
        vx := AbstractProtocol2Sum.spec spec1 spec2 },
    aspec := AbstractHotStuffView.proofSpec,
    apcall := @interpretPrivateCall M1 M2 P1 P2,
    prog := HotStuffViewImplementation.edge,
    cContextStep := AbstractProtocol2Sum.contextStep spec1 spec2
      AbstractHotStuffRound.contextStep AbstractHSViewChangeVote.contextStep,
    aContextStep := AbstractHotStuffView.contextStep }

theorem param_refinement {M1 M2 P1 P2 Nonce : Type}
    (aparams : List (Option HotStuffViewAPI.Parameters))
    (h1 : (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).aspec.ParamsOk aparams) :
    (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).cspec.ParamsOk (ProofBuilder.mapParams
        (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).prog.pp aparams) := by
  have hpp : (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).prog.pp = HotStuffViewImplementation.pp := rfl
  rw [hpp]
  obtain ⟨pub, hpub⟩ := h1
  refine ⟨⟨⟨pub.leader0, pub.view⟩, fun k q hq => ?_⟩,
    ⟨⟨pub.duration0, pub.view⟩, fun k q hq => ?_⟩⟩
  · rw [cp0_eq] at hq
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    have h := hpub k a ha
    exact HotStuffRoundAPI.PublicParameters.ext
      (congrArg HotStuffViewAPI.PublicParameters.leader0 h)
      (congrArg HotStuffViewAPI.PublicParameters.view h)
  · rw [cp1_eq] at hq
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    have h := hpub k a ha
    exact HSViewChangeVoteAPI.PublicParameters.ext
      (congrArg HotStuffViewAPI.PublicParameters.duration0 h)
      (congrArg HotStuffViewAPI.PublicParameters.view h)

theorem proof_ok {M1 M2 P1 P2 Nonce : Type} [DecidableEq M1] [DecidableEq M2] :
    ProofBuilder.EdgeOk
      (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params _
  exact
    ⟨fun h => param_refinement params h, traversal pcall crypto codec params⟩

def LeaderNamed (params : List (Option HotStuffViewAPI.Parameters)) : Prop :=
  ∀ (i : Nat) (p : HotStuffViewAPI.Parameters), HonestNode params i p →
    p.leader0 < p.size

theorem leaderNamed_map {params : List (Option HotStuffViewAPI.Parameters)}
    (h : LeaderNamed params) :
    HotStuffRoundRestriction.LeaderNamed
      (params.map
        (Option.map fun a => (HotStuffViewImplementation.pp a).1)) := by
  intro i q hq
  obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
  exact h i a ha

theorem proof_from {M1 M2 P1 P2 Nonce : Type} [DecidableEq M1]
    [DecidableEq M2] :
    ProofBuilderImplementation.EdgeFrom
      (fun dir p => ProofBuilder.Params.UI dir p ∧ LeaderNamed p)
      (fun dir => ProofBuilder.TreeFrom2ParamsOk
        (fun p => ProofBuilder.Params.UI dir p ∧
          HotStuffRoundRestriction.LeaderNamed p)
        (ProofBuilder.Params.UI dir))
      (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)) := by
  refine ⟨proof_ok, fun _ _ _ => trivial, fun dir params h => ?_⟩
  have hu := HotStuffViewImplementation.pp_ui h.1
  have hn := leaderNamed_map h.2
  have hpp : (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).prog.pp = HotStuffViewImplementation.pp := rfl
  simp only [ProofBuilder.TreeFrom2ParamsOk, hpp] at hu ⊢
  rw [cp0_eq] at hu ⊢
  exact ⟨⟨hu.1, hn⟩, hu.2⟩

end HotStuffViewRestriction
