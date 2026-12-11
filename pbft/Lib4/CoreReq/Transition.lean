import Lib4.CoreReq.Step
import Lib4.CoreReq.Guards
import Framework.Link.AbstractProof

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

noncomputable def aState (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) : AbstractCoreReq.State :=
  ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st

noncomputable def aTrans {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce) :
    AbstractCoreReq.Transition Nonce :=
  { base := NetworkAbstraction.filterTransition st tr,
    abs := interpretTransition crypto addr codec cparams st tr }

theorem mc_a_nodes_getElem!
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (i : Nat) :
    (aState codec cparams st).nodes[i]! =
      (st.nodes[i]!).map (interpretNodeHelper codec) := by
  simp only [aState, ProofBuilder.interpretStateExtra]
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_pos _ i hi]
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all [interpretNode]
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_neg _ i hi]
    rfl

theorem mc_a_nodes_length
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) :
    (aState codec cparams st).nodes.length = st.nodes.length := by
  simp [aState, ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]

theorem a_nodeAt (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State)
    (id : Nat) : (aState codec cparams st).nodes.length = st.nodes.length ∧
    (id < st.nodes.length →
      (aState codec cparams st).nodes[id]!.isSome = st.nodes[id]!.isSome) ∧
    (id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      (aState codec cparams st).nodes[id]!.get! =
        interpretNodeHelper codec st.nodes[id]!.get!) := by
  refine ⟨mc_a_nodes_length codec cparams st, fun _ => ?_, fun ⟨_, h⟩ => ?_⟩
  · rw [mc_a_nodes_getElem!]; cases st.nodes[id]! <;> rfl
  · rw [mc_a_nodes_getElem!]; cases hc : st.nodes[id]! <;> simp_all

theorem mc_aTrans_base {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (dest : Nat) (ctx : CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    (aTrans crypto addr codec cparams st (.local_ dest ctx l)).base =
      .local_ dest ctx l := by
  simp [aTrans, NetworkAbstraction.filterTransition]

theorem mc_nodeInvarAt {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes Message}
    {cparams : List (Option CoreAPI.Parameters)}
    {st : State}
    (h : Invar crypto addr codec cparams st) (id : Nat)
    (h1 : id < st.nodes.length)
    (h2 : st.nodes[id]!.isSome = true) : NodeInvar st st.nodes[id]!.get! id :=
  h.nodes id ⟨h1, h2⟩

theorem tr_clockAt
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (id : Nat) (h : HonestAt st.nodes id) :
    AbstractCoreReq.clockAt (aState codec cparams st) id =
      stepTime st id := by
  have hc : (aState codec cparams st).extra.clocks = clocksOf st := rfl
  unfold AbstractCoreReq.clockAt stepTime
  rw [hc]
  by_cases hm : id ∈ st.sched.donet
  · have hm' : id ∈ clocksOf st := by simp [clocksOf, hm, h]
    simp only [hm', ↓reduceDIte, ite_eq_left hm, Dafny.Map.get_eq_get!]
    simp [Dafny.Map.get!, clocksOf, Dafny.Map.get?_filter, h]
  · have hm' : id ∉ clocksOf st := by simp [clocksOf, hm]
    simp only [hm', ↓reduceDIte, ite_eq_right hm]

theorem tr_max (a b : Nat) (h : b ≤ a) :
    (if a > b then a else b) = a := by
  split <;> omega

theorem tr_max_clamp (a b c : Nat) (hab : b ≤ a) (hac : a ≤ c) :
    (if (if a > b then a else b) > c then c else (if a > b then a else b)) =
      a := by
  rw [tr_max a b hab]; split <;> omega

theorem tr_stepNow {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State)
    (h : Invar crypto addr codec cparams st) (dest : Nat)
    (hd : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) (hclk : rt.sys.clock () = stepTime st dest) :
    AbstractCoreReq.stepNow (aState codec cparams st) dest
        (interpretNodeHelper codec st.nodes[dest]!.get!) = stepTime st dest ∧
      now st.nodes[dest]!.get! rt = stepTime st dest := by
  have hinv := mc_nodeInvarAt h dest hd hs
  have hTle : stepTime st dest ≤ st.sched.time := by
    unfold stepTime; split
    · exact h.net.donet dest (by assumption)
    · exact Nat.zero_le _
  have hnt : st.nodes[dest]!.get!.time ≤ stepTime st dest :=
      hinv.time
  have e2 : (interpretNodeHelper codec st.nodes[dest]!.get!).time =
      st.nodes[dest]!.get!.time := rfl
  have htime : (aState codec cparams st).time = st.sched.time := rfl
  refine ⟨?_, ?_⟩
  · simp only [AbstractCoreReq.stepNow, tr_clockAt codec cparams st dest
        ⟨hd, hs⟩, e2, htime]
    exact tr_max_clamp _ _ _ hnt hTle
  · simp only [now, hclk]
    exact tr_max _ _ hnt

noncomputable def aNext {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) :
    AbstractCoreReq.State →
      AbstractCoreReq.Transition Nonce →
      AbstractCoreReq.State :=
  ProofBuilder.next AbstractCoreReq.TickOk
    (AbstractCoreReq.nextBase (privateCall crypto codec) crypto codec)
    (AbstractCoreReq.nextNode (privateCall crypto codec) crypto codec)

theorem tr_nextNodes_get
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

theorem tr_aNext_nodes {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (ast : AbstractCoreReq.State)
    (atr : AbstractCoreReq.Transition Nonce) :
    (aNext crypto codec ast atr).nodes =
      match atr.base with
      | .global _ => ast.nodes
      | .local_ _ _ _ => ProofBuilder.nextNodes
          (AbstractCoreReq.nextNode (privateCall crypto codec) crypto codec)
          ast atr := by
  simp only [aNext, ProofBuilder.next]
  rcases hb : atr.base with g | ⟨d, c, l⟩
  · split_ifs
    · rfl
    · cases g <;> rfl
  · rw [ite_eq_right (by simp)]

end CoreReqRemoveNetwork
