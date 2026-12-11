import Lib4H.HotStuffLogService.StoredInv
import Lib4H.HotStuffLogService.CertVoted
import Lib4H.HotStuffLogService.IndepFacts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace VotedStored

open CertVoted LiveRef LiveGlue Measure MeasureV3

variable {M CS P1 P2 Nonce : Type}

def CertVotedLS (st : State P1 P2) : Prop := CertVotedX (chainSt st)

def StoresAt (st : State P1 P2) (h : NodeID) (v : View) : Prop :=
  ∃ hnode b cv, HonestNode (csSt st).nodes h hnode ∧
    hnode.store.get? v = some b ∧ hnode.certs.get? v = some cv ∧
    HotStuffBlock.blockOfValue cv.2 = some b

def VotedOk (st : State P1 P2) : Prop :=
  ∀ id n u pay, HonestNode (chainSt st).nodes id n → (n.views u).voted = true →
    (n.views u).vote = some pay →
    ∃ prop, HotStuffBlock.decodeProposal pay = some prop ∧
      AbstractChain.extendsHighQC u prop.block prop.highQC = true ∧
      ∀ c, prop.highQC = some c → StoresAt st id c.view

def VoteStoresStep (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  ∀ (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query),
    InvarLive wf pcall0 crypto codec st → StepQueryValid pcall0 crypto codec st tr qy →
    ∀ id (n : AbstractChain.Node) u pay prop c ctx l,
      HonestNode (chainSt st).nodes id n →
      (JoinStep.chainTr wf crypto codec st tr qy).base = .local_ id ctx l →
      AbstractChain.votePay (chainPC pcall0 codec) (chainSt st).extra.priv ctx.toReads id
        (EnumeratedNetwork.transitionEvent crypto
          (JoinStep.chainTr wf crypto codec st tr qy).base) u = some pay →
      HotStuffBlock.decodeProposal pay = some prop → prop.highQC = some c →
      StoresAt (nextState wf pcall0 crypto codec st tr qy) id c.view

theorem honest_chain_back {st : State P1 P2} {id : NodeID} {x : AbstractChain.Node}
    (h : HonestNode (chainSt st).nodes id x) :
    ∃ n, HonestNode st.nodes id n ∧ x = n.first.first := by
  have h2 : (AbstractProtocol2Sum.nodes1 (AbstractProtocol2Sum.nodes1 st.nodes))[id]! =
      some x := honestNode_iff_getElem!.1 h
  rw [AbstractProtocol2Sum.nodes1_getElem!, AbstractProtocol2Sum.nodes1_getElem!] at h2
  cases hn : st.nodes[id]! with
  | none => rw [hn] at h2; cases h2
  | some n =>
    rw [hn] at h2
    exact ⟨n, honestNode_iff_getElem!.2 hn, (Option.some.inj h2).symm⟩

theorem honest_chain_fwd (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    {id : NodeID} {x : AbstractChain.Node} (h : HonestNode (chainSt st).nodes id x) :
    HonestNode (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes id
      (AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
        (JoinStep.chainTr wf crypto codec st tr qy) id x) := by
  obtain ⟨n, hn, rfl⟩ := honest_chain_back h
  obtain ⟨n', hn'⟩ := IndepFacts.honest_next wf pcall0 crypto codec st tr qy hn
  obtain ⟨n0, hn0, e1, -, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  obtain rfl := HonestNode.unique hn0 hn
  rw [← e1]
  exact honest_nodes1 (honest_nodes1 hn')

theorem honest_chain_bwd (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    {id : NodeID} {x' : AbstractChain.Node}
    (h : HonestNode (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes id x') :
    ∃ x, HonestNode (chainSt st).nodes id x ∧
      x' = AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
        (JoinStep.chainTr wf crypto codec st tr qy) id x := by
  obtain ⟨n', hn', rfl⟩ := honest_chain_back h
  obtain ⟨n0, hn0, e1, -, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  exact ⟨n0.first.first, honest_nodes1 (honest_nodes1 hn0), e1⟩

theorem certVotedLS_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : CertVotedLS st := by
  obtain ⟨⟨_, _, _, hcert, _⟩, _, _⟩ := hi
  exact certVotedX_init _ (fun u => Option.isNone_iff_eq_none.1 (hcert u))

theorem certVotedLS_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (h : CertVotedLS st) : CertVotedLS (nextState wf pcall0 crypto codec st tr qy) := by
  intro u b hb
  have hfin : ∀ id n pay, HonestNode (chainSt st).nodes id n →
      ((AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
        (JoinStep.chainTr wf crypto codec st tr qy) id n).views u).voted = true →
      ((AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
        (JoinStep.chainTr wf crypto codec st tr qy) id n).views u).vote = some pay →
      AbstractChain.proposalBlock pay = some b →
      ∃ id n pay, HonestNode (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes id n ∧
        (n.views u).voted = true ∧ (n.views u).vote = some pay ∧
        AbstractChain.proposalBlock pay = some b :=
    fun id n pay hn h1 h2 h3 =>
      ⟨id, _, pay, honest_chain_fwd wf pcall0 crypto codec st tr qy hn, h1, h2, h3⟩
  rcases JoinStep.nextState_extra_cases wf pcall0 crypto codec st tr qy with e | ⟨e, -, -⟩
  · have hb0 : (chainSt st).extra.certified u = some b := by
      have : (chainSt (nextState wf pcall0 crypto codec st tr qy)).extra =
          (chainSt st).extra := by
        show (nextState wf pcall0 crypto codec st tr qy).extra.first.first = st.extra.first.first
        rw [e]
      rw [← this]; exact hb
    obtain ⟨id, n, pay, hn, h1, h2, h3⟩ := h u b hb0
    obtain ⟨k1, k2⟩ := voted_keep (chainPC pcall0 codec) crypto (chainSt st)
      (JoinStep.chainTr wf crypto codec st tr qy) id n u h1
    exact hfin id n pay hn k1 (k2.trans h2) h3
  · have hb1 : (AbstractChain.nextBase (chainPC pcall0 codec) crypto (chainSt st)
        (JoinStep.chainTr wf crypto codec st tr qy)).certified u = some b := by
      rw [← e]; exact hb
    obtain ⟨id, n, pay, hn, h1, h2, h3⟩ := certVoted_nextBase _ crypto _ _ h u b hb1
    exact hfin id n pay hn h1 h2 h3

theorem unseal_extends {P1 : Type} (pcall : AbstractChain.PrivateCall P1) (priv : P1)
    (r : ChainAPI.Reads) (w : View) (pay : ViewProof)
    (h : (AbstractChain.unsealAt pcall priv r w pay ()).isSome = true) :
    ∃ prop, HotStuffBlock.decodeProposal pay = some prop ∧
      AbstractChain.extendsHighQC w prop.block prop.highQC = true := by
  unfold AbstractChain.unsealAt at h
  cases hd : HotStuffBlock.decodeProposal pay with
  | none => simp [hd, RuntimeLibrary.futureNone] at h
  | some prop =>
    refine ⟨prop, rfl, ?_⟩
    by_contra hx
    simp only [Bool.not_eq_true] at hx
    simp [hd, hx, RuntimeLibrary.futureNone] at h

theorem vote_new {P1 : Type} (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State P1)
    (T : AbstractChain.Transition P1 Nonce) (id : NodeID) (n : AbstractChain.Node) (u : View)
    (pay : ViewProof) (h0 : (n.views u).voted = false)
    (h1 : ((AbstractChain.nextNode pcall crypto S T id n).views u).voted = true)
    (h2 : ((AbstractChain.nextNode pcall crypto S T id n).views u).vote = some pay) :
    ∃ ctx l, T.base = .local_ id ctx l ∧
      AbstractChain.votePay pcall S.extra.priv ctx.toReads id
        (EnumeratedNetwork.transitionEvent crypto T.base) u = some pay := by
  unfold AbstractChain.nextNode at h1 h2
  cases hb : T.base with
  | global g => simp [hb, h0] at h1
  | local_ d ctx l =>
    simp only [hb] at h1 h2
    by_cases hid : id = d ∧ id < S.nodes.length
    · rw [if_pos hid] at h1 h2
      obtain ⟨rfl, -⟩ := hid
      refine ⟨ctx, l, rfl, ?_⟩
      simp only [AbstractChain.nextNodeLocal, AbstractChain.nextViewNode, hb] at h1 h2
      simp_all
    · rw [if_neg hid] at h1
      simp [h0] at h1

theorem votePay_unseal {P1 : Type} (pcall : AbstractChain.PrivateCall P1) (priv : P1)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View) (pay : ViewProof)
    (h : AbstractChain.votePay pcall priv r id evt w = some pay) :
    (AbstractChain.unsealAt pcall priv r w pay ()).isSome = true := by
  cases evt with
  | message msg sigs =>
    simp only [AbstractChain.votePay] at h
    by_cases hm : pcall.msgView msg = some w
    · rw [if_pos hm] at h
      cases hp : pcall.pproof w (AbstractChain.unsealAt pcall priv r w) priv id msg sigs with
      | none => simp [hp] at h
      | some p =>
        simp only [hp] at h
        by_cases hu : (AbstractChain.unsealAt pcall priv r w p ()).isSome = true
        · rw [if_pos hu] at h; cases h; exact hu
        · rw [if_neg hu] at h; cases h
    · rw [if_neg hm] at h; cases h
  | _ => simp [AbstractChain.votePay] at h

theorem votedOk_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : VotedOk st := by
  obtain ⟨⟨hnodes, _⟩, _, _⟩ := hi
  intro id n u pay hn hv
  rw [hnodes id n hn] at hv
  simp [AbstractChain.initNode, AbstractChain.initViewNode] at hv

theorem votedOk_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hvs : VoteStoresStep wf pcall0 crypto codec)
    (h : VotedOk st) : VotedOk (nextState wf pcall0 crypto codec st tr qy) := by
  intro id x' u pay hx' hv hvote
  obtain ⟨x, hx, rfl⟩ := honest_chain_bwd wf pcall0 crypto codec st tr qy hx'
  cases h0 : (x.views u).voted with
  | true =>
    obtain ⟨-, k2⟩ := voted_keep (chainPC pcall0 codec) crypto (chainSt st)
      (JoinStep.chainTr wf crypto codec st tr qy) id x u h0
    obtain ⟨prop, hd, he, hs⟩ := h id x u pay hx h0 (k2.symm.trans hvote)
    exact ⟨prop, hd, he, fun c hc =>
      IndepFacts.storesView_next wf pcall0 crypto codec st tr qy hI hq id c.view (hs c hc)⟩
  | false =>
    obtain ⟨ctx, l, hb, hvp⟩ := vote_new _ crypto _ _ id x u pay h0 hv hvote
    obtain ⟨prop, hd, he⟩ := unseal_extends _ _ _ _ _ (votePay_unseal _ _ _ _ _ _ _ hvp)
    exact ⟨prop, hd, he, fun c hc => hvs st tr qy hI hq id x u pay prop c ctx l hx hb hvp hd hc⟩

theorem certParentStored_of {st : State P1 P2} (hc : CertVotedLS st) (hv : VotedOk st) :
    StoredInv.CertParentStored st := by
  intro u b p hb hp
  obtain ⟨id, n, pay, hn, h1, h2, h3⟩ := hc u b hb
  obtain ⟨prop, hd, he, hs⟩ := hv id n u pay hn h1 h2
  have hpb : prop.block = b := by
    simp only [AbstractChain.proposalBlock, hd, Option.map_some] at h3
    exact Option.some.inj h3
  subst hpb
  cases hq : prop.highQC with
  | none => simp [AbstractChain.extendsHighQC, hq, hp] at he
  | some c =>
    have hpc : c.view = p := by
      simp only [AbstractChain.extendsHighQC, hq, Bool.and_eq_true, decide_eq_true_eq, hp,
        Option.some.injEq] at he
      first | exact he.2.symm | exact he.2
    subst hpc
    obtain ⟨hnode, b', cv, hh, hs1, hs2, hs3⟩ := hs c hq
    exact ⟨id, hnode, b', cv, hh, hs1, hs2, hs3⟩

end VotedStored

end HotStuffLogServiceRestriction
