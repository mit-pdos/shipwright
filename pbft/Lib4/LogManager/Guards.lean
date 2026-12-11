import Lib4.LogManager.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (SeqNum ViewProof)
open Classical

namespace AbstractLogManager

variable {Private Nonce : Type}

theorem get_eq_get! (o : Option Node) (h : o.isSome = true) :
    o.get h = o.get! := by
  cases o <;> simp_all

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, ∀ h : id < nodes.length ∧ nodes[id]!.isSome = true,
        nodes[id]!.get h.2 = initNode := by
  simp only [InitNodes]
  constructor
  · intro h id g
    have := h id _ (honestNode_of_guard g)
    simpa using this
  · intro h id node hn
    have := h id hn.guard
    rw [hn.get hn.guard] at this
    exact this

theorem clocksOk_iff (st : State Private) : ClocksOk st ↔
      ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
        ∃ h : id ∈ st.extra.clocks, st.time ≤
          st.extra.clocks.get id h + st.delay := by
  simp only [ClocksOk]
  exact forall_congr' fun id => forall_honest_iff st.nodes id _

theorem agreeing_eq (st : State Private)
    (votes : Dafny.Map NodeID Runtime.Message) (w : NodeID) :
    agreeing st votes w = votes.keys.filter (fun v =>
        v < st.nodes.length ∧ st.nodes[v]!.isSome = true ∧
            votes.get! v = votes.get! w) := by
  unfold agreeing
  congr 1
  ext v
  simp only [honestNode_iff_guard, and_assoc]

theorem ckcheckSecure_iff (pcall : PrivateCall Private) (st : State Private) :
    CkcheckSecure pcall st ↔
      ∀ (num : SeqNum) (cert : Runtime.Message) (state : Runtime.Message),
        pcall.ckcheck st.extra.priv num cert = some state →
        if num = 0 then cert = ByteArray.empty ∧ state = ByteArray.empty
        else ∃ hm : Dafny.IMap.Mem st.extra.ckcast num,
          ∃ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
            ∃ hh : h ∈ Dafny.IMap.get st.extra.ckcast num hm,
              (Dafny.IMap.get st.extra.ckcast num hm).get h hh = state := by
  unfold CkcheckSecure
  simp only [honestNode_iff_guard, and_assoc]

theorem ckvoteAuthentic_iff (pcall : PrivateCall Private) (st : State Private)
    (node : Node) : CkvoteAuthentic pcall st node ↔
      (∀ (msg : Runtime.Message) (sigs : List Signature),
        (pcall.ckvote st.extra.priv msg sigs).isSome = true →
        let v := (pcall.ckvote st.extra.priv msg sigs).get!
        v.1 < st.nodes.length ∧ st.nodes[v.1]!.isSome = true →
          ∃ hm : Dafny.IMap.Mem st.extra.ckcast v.2.1,
            ∃ hh : v.1 ∈ Dafny.IMap.get st.extra.ckcast v.2.1 hm,
              (Dafny.IMap.get st.extra.ckcast v.2.1 hm).get v.1 hh = v.2.2) ∧
      (∀ (num : SeqNum) (h : NodeID),
        ∀ hn : num ∈ node.ckvotes, ∀ hh : h ∈ node.ckvotes.get num hn,
        h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
          ∃ hm : Dafny.IMap.Mem st.extra.ckcast num,
            ∃ hh' : h ∈ Dafny.IMap.get st.extra.ckcast num hm,
              (Dafny.IMap.get st.extra.ckcast num hm).get h hh' =
                (node.ckvotes.get num hn).get h hh) := by
  unfold CkvoteAuthentic
  simp only [honestNode_iff_guard]

theorem queryValid_eq (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (st : State Private)
    (id : NodeID) (evt : Event) (query : Query) :
    QueryValid pcall codec st id evt query =
      (if h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true then
        LedgerQueryValid st.extra.params.issuers st.extra.params.period query
          (st.nodes[id]!.get h.2).ledger ∧
        CheckpointQueryValid pcall st id evt query (st.nodes[id]!.get h.2) ∧
        (∀ msg : Runtime.Message, pcall.fetch msg = fetchOf codec msg) ∧
        (∀ (msg : Runtime.Message) (sigs : List Signature),
          (pcall.ckvote st.extra.priv msg sigs).isSome = true →
            fetchOf codec msg = none) ∧
        (∀ (msg : Runtime.Message) (sigs : List Signature),
          (pcall.ckvote st.extra.priv msg sigs).isSome = true →
            ∃ voter craw, codec.dec msg = some (.checkpoint voter craw)) ∧
        (∀ msg : Runtime.Message, pcall.decision msg = decisionOf codec msg) ∧
        (∀ msg : Runtime.Message, pcall.stablemsg msg = stableOf codec msg)
      else
        True) := by
  unfold QueryValid
  rw [ifHonest_eq_ite_get!]
  by_cases h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true
  · simp only [h, and_self, ↓reduceIte, ↓reduceDIte, get_eq_get! _ h.2]
  · simp only [h, ↓reduceIte, ↓reduceDIte]

end AbstractLogManager
