import Lib4H.HotStuffLogService.InvarChain
import Lib4H.HotStuffLogService.Context

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

def GenesisEntry {P1 P2 : Type} (st : State P1 P2) : Prop :=
  ∀ id node, HonestNode st.nodes id node →
    node.first.second.curView = 0 →
    node.first.second.entry = HotStuffBlock.entryGenesis

def InvarE {M CS P1 P2 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) : Prop :=
  Invar wf pcall0 crypto codec st ∧ GenesisEntry st ∧
  MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec)

theorem InvarE.msgView {M CS P1 P2 Nonce : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M CS CL P1 P2} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2}
    (h : InvarE wf pcall0 crypto codec st) :
    MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec) := h.2.2

theorem msgViewDecodes_init {M CS P1 P2 : Type}
    {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) (codec : Codec.Bytes (Message M CS CL)) :
    MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec) :=
  hi.1.2.2.2.2.2.2.2.1 (chainCodec codec)

theorem cs_nextNode_genesis {P2 Nonce : Type}
    (pcall : AbstractChainState.PrivateCall) (crypto : Cryptosystem Nonce)
    (st : AbstractChainState.State P2) (tr : AbstractChainState.Transition P2 Nonce)
    (id : NodeID) (n : AbstractChainState.Node)
    (h : n.curView = 0 → n.entry = HotStuffBlock.entryGenesis) :
    (AbstractChainState.nextNode pcall crypto st tr id n).curView = 0 →
      (AbstractChainState.nextNode pcall crypto st tr id n).entry =
        HotStuffBlock.entryGenesis := by
  unfold AbstractChainState.nextNode
  split
  · rename_i dest ctx l hb
    split_ifs
    · rcases AbstractChainState.nextNodeLocal_entry pcall crypto st tr n dest
        ctx l hb with ⟨hv, he⟩ | ⟨-, hlt⟩
      · rw [hv, he]; exact h
      · intro h0
        rw [h0] at hlt
        exact absurd hlt (Nat.not_lt_zero _)
    · exact h
  · exact h

theorem genesisEntry_init {M CS P1 P2 : Type}
    {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : GenesisEntry st := by
  intro id node hn _
  rw [(node_init hi hn).2.1]
  rfl

theorem invarE_init {M CS P1 P2 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) {st : State P1 P2}
    (hi : ChildInit pcall0 st) : InvarE wf pcall0 crypto codec st :=
  ⟨invar_init wf pcall0 crypto codec hi, genesisEntry_init hi,
   msgViewDecodes_init hi codec⟩

theorem genesisEntry_next {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hg : GenesisEntry st) :
    GenesisEntry (nextState wf pcall0 crypto codec st tr qy) := by
  intro id node' hn'
  obtain ⟨n, hn, hcase⟩ := InvarChain.next_honest_cases _ _ _ st _ hn'
  have hpre := hg id n hn
  rcases hcase with e | ⟨_, e⟩
  · subst e; exact hpre
  · subst e
    exact cs_nextNode_genesis _ crypto _ _ id n.first.second hpre

theorem invarE_next {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (h : InvarE wf pcall0 crypto codec st)
    (hnext : Invar wf pcall0 crypto codec
      (nextState wf pcall0 crypto codec st tr qy)) :
    InvarE wf pcall0 crypto codec (nextState wf pcall0 crypto codec st tr qy) :=
  ⟨hnext, genesisEntry_next wf pcall0 crypto codec st tr qy h.2.1, h.2.2⟩

end HotStuffLogServiceRestriction
