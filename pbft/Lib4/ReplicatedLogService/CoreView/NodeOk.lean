import Lib4.ReplicatedLogService.CoreView.Node

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace CoreView

variable {Private Nonce : Type}

theorem honest_get! {T : Type} [Inhabited T] {nodes : List (Option T)} {id : NodeID}
    (h1 : id < nodes.length) (h2 : nodes[id]!.isSome = true) :
    HonestNode nodes id (nodes[id]!.get h2) := by
  unfold HonestNode
  rw [List.getElem?_eq_getElem h1]
  have : nodes[id]! = nodes[id] := getElem!_pos nodes id h1
  simp only [Option.some.injEq]
  rw [← this]; simp

theorem lm_nextNode_lockstep (lp : AbstractLogManager.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (c1 : Codec.Bytes LogManagerAPI.Message)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st1 : AbstractLogManager.State Private)
    (dest id : NodeID) (c : JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractLogManager.ExtraTransition Private) (node : LMNode) :
    AbstractLogManager.nextNode lp crypto c1 st1
        { base := AbstractProtocol2Sum.lockstep1 codec (.local_ dest c l), abs := abs } id node =
      if id = dest then AbstractLogManager.nextNodeLocal lp crypto c1 st1
        { base := AbstractProtocol2Sum.lockstep1 codec (.local_ dest c l), abs := abs } node
      else node := by
  unfold AbstractLogManager.nextNode
  cases l with
  | interrupt => rfl
  | timeout _ => rfl
  | message _ _ msg _ =>
    simp only [AbstractProtocol2Sum.lockstep1]
    rcases h : codec.dec msg with _ | (m | m) <;> simp only

theorem cr_nextNode_lockstep (cp : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce) (c2 : Codec.Bytes CoreReqAPI.Message)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st2 : AbstractCoreReq.State)
    (dest id : NodeID) (c : JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCoreReq.ExtraTransition) (node : CRNode) :
    AbstractCoreReq.nextNode cp crypto c2 st2
        { base := AbstractProtocol2Sum.lockstep2 codec (.local_ dest c l), abs := abs } id node =
      if id = dest then AbstractCoreReq.nextNodeLocal cp crypto c2 st2
        { base := AbstractProtocol2Sum.lockstep2 codec (.local_ dest c l), abs := abs } node
      else node := by
  unfold AbstractCoreReq.nextNode
  cases l with
  | interrupt => rfl
  | timeout _ => rfl
  | message _ _ msg _ =>
    simp only [AbstractProtocol2Sum.lockstep2]
    rcases h : codec.dec msg with _ | (m | m) <;> simp only

theorem nodeOk (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionNode crypto codec
      (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 ctxFn Invar refst refn reftr
      (LogServiceJoin.coreSpec.extra' crypto codec pc)
      ((ReplicatedLogServiceRestriction.lsCoreSpec (P2 := Private) (Nonce := Nonce)).extra' crypto codec
        (apcall pc))
      (LogServiceJoin.coreSpec.node' crypto codec pc)
      ((ReplicatedLogServiceRestriction.lsCoreSpec (P2 := Private) (Nonce := Nonce)).node' crypto codec
        (apcall pc))
      (LogServiceJoin.coreSpec (Nonce := Nonce)).Tickp (qokE pc crypto codec) (fun _ _ => True) := by
  intro st tr query id h
  obtain ⟨⟨hpar, hclk, hx1, -, hts⟩, ⟨hqv1, hqv2⟩, hid, hsome, -⟩ := h
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ dest cctx l =>
    have hn := honest_get! hid hsome
    generalize st.nodes[id]!.get hsome = n at hn ⊢
    replace hpar := hpar ⟨id, n, hn⟩
    simp only [refn, mergeNode, LogServiceJoin.coreSpec, AbstractProtocol2Sum.spec,
      AbstractProtocol2Sum.node, AbstractLogManager.spec, AbstractCoreReq.spec,
      ReplicatedLogServiceRestriction.lsCoreSpec, ProofBuilder.Vertex.build,
      AbstractCore.nextNode,
      AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.transition2,
      ProofBuilder.restrictTransition, AbstractProtocol2Sum.wrapTransition]
    by_cases hd : id = dest
    · subst hd
      have hlive : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := ⟨hid, hsome⟩
      obtain ⟨q, rfl⟩ : ∃ q, query = some q := Option.isSome_iff_exists.1 (hqv1.1 hlive)
      obtain ⟨e, hre, hq⟩ := hqv2 q rfl
      obtain ⟨hq1, hq2⟩ := hq
      simp only [AbstractLogManager.spec, AbstractCoreReq.spec,
        ProofBuilder.Vertex.build] at hq1 hq2
      have hl := lmFacts_of (honest_state1 hn) hq1
      have hc := (crFacts_of (honest_state2 hn) hq2).rel hre
      obtain ⟨-, hx⟩ := hx1 id n hn
      rw [ite_eq_left hlive, lm_nextNode_lockstep, cr_nextNode_lockstep, ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_left rfl]
      cases l with
      | timeout t =>
        exact node_timeout pc crypto codec st id n hx q hl.quiet hl.initial cctx t abs
      | interrupt =>
        exact node_interrupt pc crypto codec st id n hpar hclk (hts id n hn).1 q hl hc
          cctx abs
      | message created src msg presigs =>
        exact node_message pc crypto codec st id n hpar hclk (hts id n hn).1 q created src
          msg presigs
          hl hc cctx abs
    · split_ifs <;>
      rw [lm_nextNode_lockstep, cr_nextNode_lockstep, ite_eq_right hd, ite_eq_right hd]

end CoreView
