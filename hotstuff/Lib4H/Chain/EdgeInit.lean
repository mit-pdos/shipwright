import Lib4H.Chain.EdgeInvar

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open Classical

namespace ChainRestriction

def InitRecords (nodes : List (Option Node)) : Prop :=
  ∀ id n w, HonestNode nodes id n → viewNode n w = AbstractHotStuffView.initNode

theorem computePrepareSend_none (nodes : List (Option Node)) (w : View)
    (h : InitRecords nodes) :
    AbstractHotStuffView.computePrepareSend (viewNodes nodes w) = none := by
  cases hp : AbstractHotStuffView.computePrepareSend (viewNodes nodes w) with
  | none => rfl
  | some val =>
    obtain ⟨id, n, hn, hpv⟩ := prepare_voter_exists nodes w val hp
    rw [h id n w hn] at hpv
    simp [AbstractHotStuffView.initNode] at hpv

theorem computePrecommitSend_none (nodes : List (Option Node)) (w : View)
    (h : InitRecords nodes) :
    AbstractHotStuffView.computePrecommitSend (viewNodes nodes w) = none := by
  cases hp : AbstractHotStuffView.computePrecommitSend (viewNodes nodes w) with
  | none => rfl
  | some val =>
    obtain ⟨id, n, hn, hf⟩ := found_node nodes w
      (AbstractHotStuffView.nodesPrecommitSends (viewNodes nodes w))
      (by simp [AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen])
      (fun n => if n.pcommit = true then n.pcert.map (·.2) else none) val
      (by unfold AbstractHotStuffView.computePrecommitSend at hp; exact hp)
    rw [h id n w hn] at hf
    simp [AbstractHotStuffView.initNode] at hf

theorem computeCommitSend_none (nodes : List (Option Node)) (w : View)
    (h : InitRecords nodes) :
    AbstractHotStuffView.computeCommitSend (viewNodes nodes w) = none := by
  cases hp : AbstractHotStuffView.computeCommitSend (viewNodes nodes w) with
  | none => rfl
  | some val =>
    obtain ⟨id, n, hn, hf⟩ := found_node nodes w
      (AbstractHotStuffView.nodesCommitSends (viewNodes nodes w))
      (by simp [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen])
      (fun n => if n.cvote = true then n.lock.map (·.2) else none) val
      (by unfold AbstractHotStuffView.computeCommitSend at hp; exact hp)
    rw [h id n w hn] at hf
    simp [AbstractHotStuffView.initNode] at hf

theorem edgeInvar_of_initRecords {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h : InitRecords st.nodes) :
    EdgeInvar pcall0 codec st ∧ VotesInvar pcall0 codec st ∧
      NodeCertsChecked pcall0 codec st := by
  have hcert : ∀ w, interpretCertified st w = none := fun w => by
    simp [interpretCertified, computePrepareSend_none st.nodes w h]
  have hpre : ∀ w, interpretPrecommitted st w = false := fun w => by
    simp [interpretPrecommitted, computePrecommitSend_none st.nodes w h]
  have hcom : ∀ w, interpretCommitted st w = false := fun w => by
    simp [interpretCommitted, computeCommitSend_none st.nodes w h]
  have hnode : ∀ id n, HonestNode st.nodes id n →
      (∀ u, VoteSoundAt pcall0 codec st u (viewNode n u)) ∧ VotedAboveAt n ∧
      CommitVoteLockedAt n := by
    intro id n hn
    refine ⟨fun u val pay hp => ?_, fun v u val pay _ hc _ => ?_,
      fun v hc => ?_⟩
    · rw [h id n u hn] at hp; simp [AbstractHotStuffView.initNode] at hp
    · rw [h id n v hn] at hc; simp [AbstractHotStuffView.initNode] at hc
    · rw [h id n v hn] at hc; simp [AbstractHotStuffView.initNode] at hc
  refine ⟨⟨⟨fun w b hb => ?_, fun v u b hv _ _ => ?_, fun w hw => ?_⟩,
    hnode⟩, fun id n hn => ⟨(hnode id n hn).1, (hnode id n hn).2.1⟩,
    fun id n w hn => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · rw [hcert w] at hb; cases hb
  · rw [hcom v] at hv; cases hv
  · rw [hpre w, hcom w] at hw; simp at hw
  · rw [h id n w hn] at hc; simp [AbstractHotStuffView.initNode] at hc
  · rw [h id n w hn] at hc; simp [AbstractHotStuffView.initNode] at hc

theorem honestNode_nodesOverNat (nodes : List (Option Node)) (id : NodeID)
    (n : Node) (w : View) (x : AbstractHotStuffView.Node)
    (hn : HonestNode nodes id n) (hx : n w = some x) :
    HonestNode (ProofBuilder.nodesOverNat nodes w) id x := by
  have hid : id < nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  have hget : nodes[id] = some n := by
    have hn' : nodes[id]? = some (some n) := hn
    rw [List.getElem?_eq_getElem hid] at hn'; simpa using hn'
  simp only [HonestNode, ProofBuilder.nodesOverNat, Dafny.Seq.gen,
    List.getElem?_ofFn]
  simp [hid, hget, Dafny.IMap.Mem, Dafny.IMap.get, hx]

theorem initRecords_of_init {MPP M P Nonce : Type}
    (pgen : Nat → MPP → HotStuffViewAPI.Parameters)
    (pcall0 : PrePrivateCall M P) (params : List (Option MPP)) (st : State P)
    (h : ProofBuilder.TreeOverNatInit pgen
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 params st) :
    InitRecords st.nodes := by
  intro id n w hn
  simp only [viewNode]
  cases hx : n w with
  | none => rfl
  | some x =>
    obtain ⟨_, _, _, hi⟩ := h w
    exact hi.1 id x (honestNode_nodesOverNat st.nodes id n w x hn hx)

theorem edgeInvar_init {MPP M P Nonce : Type}
    (pgen : Nat → MPP → HotStuffViewAPI.Parameters)
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (params : List (Option MPP)) (st : State P)
    (h : ProofBuilder.TreeOverNatInit pgen
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 params st) :
    EdgeInvar pcall0 codec st ∧ VotesInvar pcall0 codec st ∧
      NodeCertsChecked pcall0 codec st :=
  edgeInvar_of_initRecords pcall0 codec st (initRecords_of_init pgen pcall0
    params st h)

end ChainRestriction
