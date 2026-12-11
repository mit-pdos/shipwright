import Lib4.ReplicatedLogService.CoreView.Obligations

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
set_option linter.deprecated false

namespace CoreView

variable {Private Nonce : Type}

theorem honest_params_of {T P : Type} {nodes : List (Option T)} {params : List (Option P)}
    {i : NodeID} {n : T} (h : HonestNode nodes i n)
    (he : ProofBuilder.honestNodes nodes = ProofBuilder.honestNodes params) :
    ∃ p, HonestNode params i p := by
  rw [ProofBuilder.honestNodes_eq_map, ProofBuilder.honestNodes_eq_map] at he
  have := congrArg (·[i]?) he
  simp only [List.getElem?_map] at this
  unfold HonestNode at h ⊢
  rw [h] at this
  rcases hp : params[i]? with _ | p
  · rw [hp] at this; cases this
  · rw [hp] at this
    rcases p with _ | p
    · simp at this
    · exact ⟨p, rfl⟩

theorem stateOk (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (params : List (Option CoreAPI.Parameters)) :
    StateOk pc crypto codec params := by
  intro st
  refine ⟨fun hi => ?_, fun ⟨_, ht⟩ => ?_⟩
  · obtain ⟨hpat, -, ⟨hp1, hi1⟩, ⟨hp2, hi2⟩⟩ := hi
    simp only [cp0_eq, cp1_eq] at hp1 hp2
    rw [cp0_eq] at hi1
    rw [cp1_eq] at hi2
    simp only [AbstractLogManager.spec, AbstractCoreReq.spec, ProofBuilder.Vertex.build] at hi1 hi2
    obtain ⟨hn1, hc1, hk1, hf1, hd1, hs1, hcc1⟩ := hi1
    obtain ⟨hn2, hc2, hl2⟩ := hi2
    have hnode : ∀ id n, HonestNode st.nodes id n →
        n.first = AbstractLogManager.initNode ∧ n.second = AbstractCoreReq.initNode :=
      fun id n hn => ⟨hn1 id n.first (honest_state1 hn), hn2 id n.second (honest_state2 hn)⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨id, n, hn⟩
      obtain ⟨p, hp⟩ := honest_params_of hn
        (hpat.trans (ProofBuilder.honestNodes_mapParams pp params))
      exact (hp1 id p hp).symm.trans (hp2 id p hp)
    · exact hc1.trans hc2.symm
    · intro id n hn
      obtain ⟨h1, h2⟩ := hnode id n hn
      rw [h1, h2]
      exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    · intro id h
      exfalso
      have : st.extra.second.clocks = Dafny.Map.empty := hc2
      rw [this] at h
      exact Dafny.Map.not_mem_empty id h
    · intro id n hn
      rw [(hnode id n hn).1, (hnode id n hn).2]
      exact ⟨rfl, rfl⟩
    · exact hp2
    · refine ⟨?_, hc2, hl2, hk1, hf1, hd1, hs1, hcc1⟩
      intro id m hm
      obtain ⟨n, hn, rfl⟩ := ast_honest_inv codec st id m hm
      obtain ⟨h1, h2⟩ := hnode id n hn
      exact (mk_eq_initNode n.first n.second).2 ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
  · obtain ⟨ht1, ht2⟩ := ht
    intro hs
    obtain ⟨-, hd1, hd2, hd3, hd4⟩ := ht1 hs
    obtain ⟨hc, hl⟩ := ht2 hs
    refine ⟨fun id m hm => ?_, hl, hd1, hd2, hd3, hd4⟩
    obtain ⟨n, hn, rfl⟩ := ast_honest_inv codec st id m hm
    exact hc id n.second (honest_state2 hn)

end CoreView
