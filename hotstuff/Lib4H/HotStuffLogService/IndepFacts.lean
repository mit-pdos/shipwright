import Lib4H.HotStuffLogService.LiveTaskLS
import Lib4H.HotStuffLogService.IndepFacts2
open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace IndepFacts

open LiveRef LiveGlue
open Measure MeasureV3
open PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts

theorem honest_fwd {E T N C Nonce : Type}
    (tickOk : ProofBuilder.AbstractState E N → Prop)
    (ne : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → E)
    (nn : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (st : ProofBuilder.AbstractState E N)
    (tr : AbstractNetwork.Transition C Nonce T) {id : NodeID} {n : N}
    (h : HonestNode st.nodes id n) :
    ∃ n', HonestNode (ProofBuilder.next tickOk ne nn st tr).nodes id n' := by
  have hl : id < st.nodes.length := HonestNode.lt h
  unfold ProofBuilder.next
  split_ifs with ht
  · exact ⟨n, h⟩
  · rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · cases g <;> exact ⟨n, h⟩
    · refine ⟨nn st ⟨.local_ d c l, abs⟩ id n, ?_⟩
      have hget : st.nodes[id] = some n := by
        unfold HonestNode at h
        rw [List.getElem?_eq_getElem hl] at h
        exact Option.some.inj h
      unfold HonestNode
      simp only [ProofBuilder.nextNodes, Dafny.Seq.gen, List.getElem?_ofFn]
      rw [dif_pos hl]
      simp [hget]

variable {M CS P1 P2 Nonce : Type}

theorem honest_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) {id : NodeID} {n : Node}
    (h : HonestNode st.nodes id n) :
    ∃ n', HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id n' :=
  honest_fwd _ _ _ st _ h

theorem honest_cs_back {st : State P1 P2} {id : NodeID} {x : CsNode}
    (h : HonestNode (csSt st).nodes id x) :
    ∃ n, HonestNode st.nodes id n ∧ x = n.first.second := by
  have h2 : (AbstractProtocol2Sum.nodes2 (AbstractProtocol2Sum.nodes1 st.nodes))[id]! =
      some x := honestNode_iff_getElem!.1 h
  rw [AbstractProtocol2Sum.nodes2_getElem!, AbstractProtocol2Sum.nodes1_getElem!] at h2
  cases hn : st.nodes[id]! with
  | none => rw [hn] at h2; cases h2
  | some n =>
    rw [hn] at h2
    exact ⟨n, honestNode_iff_getElem!.2 hn, (Option.some.inj h2).symm⟩

theorem storesView_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (h : NodeID) (v : View)
    (hs : ∃ hnode b cv, HonestNode (csSt st).nodes h hnode ∧
      hnode.store.get? v = some b ∧ hnode.certs.get? v = some cv ∧
      HotStuffBlock.blockOfValue cv.2 = some b) :
    ∃ hnode b cv, HonestNode (csSt (nextState wf pcall0 crypto codec st tr qy)).nodes h hnode ∧
      hnode.store.get? v = some b ∧ hnode.certs.get? v = some cv ∧
      HotStuffBlock.blockOfValue cv.2 = some b := by
  obtain ⟨hnode, b, cv, hh, hb, hc, hbv⟩ := hs
  obtain ⟨n, hn, rfl⟩ := honest_cs_back hh
  obtain ⟨n', hn'⟩ := honest_next wf pcall0 crypto codec st tr qy hn
  have hinv := hI.1.1
  have hinv' := (invarLive_next wf pcall0 crypto codec st tr qy hI hq).1.1
  have hg := grows_of_inv (csPC pcall0 codec) crypto (csSt st)
    (JoinStep.csTr wf crypto codec st tr qy) h n.first.second (hinv.2.2.2 h n hn).1
  rw [← (node_join wf pcall0 crypto codec st tr qy hn hn').1] at hg
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (hg.stored v (by rw [hb]; rfl))
  have e1 := storeCert (hinv.2.2.2 h n hn) hb
  have e1' := (InvarChain.chainGrows_next wf pcall0 crypto codec st tr qy).2.1 v b e1
  have e2 := storeCert (hinv'.2.2.2 h n' hn') hb'
  rw [e1'] at e2
  obtain rfl := Option.some.inj e2
  exact ⟨n'.first.second, b, cv, honest_nodes2 (honest_nodes1 hn'), hb', hg.certs v cv hc, hbv⟩

theorem decidedViewUnique_of {ch : AbstractChain.ExtraState P1} (hs : ChainSafe ch) :
    DecidedViewUnique ch := by
  obtain ⟨hwf, hce, _⟩ := hs
  rintro n u u' ⟨w, bw, b, hw, hbw, hb, he, hn⟩ ⟨w', bw', b', hw', hbw', hb', he', hn'⟩
  rcases Nat.le_total w w' with hle | hle
  · have h2 := LogFacts.extends_trans (hce w w' bw' hw hle hbw') bw u hbw' hbw he
    exact LogFacts.extends_unique hwf h2 hbw' u' b b' he' hb hb' (hn.trans hn'.symm)
  · have h2 := LogFacts.extends_trans (hce w' w bw hw' hle hbw) bw' u' hbw hbw' he'
    exact (LogFacts.extends_unique hwf h2 hbw u b' b he hb' hb (hn'.trans hn.symm)).symm

theorem viewUnique_of {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2}
    (hI : InvarLive wf pcall0 crypto codec st) : DecidedViewUnique st.extra.first.first :=
  decidedViewUnique_of hI.1.1.1

theorem commitKept_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (src : NodeID)
    (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) :
    ∀ node h, HonestNode st.nodes src node → Covered node.first.second h →
      ∃ node', HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src node' ∧
        Covered node'.first.second h := by
  intro node h hn ⟨ch, hch, hle⟩
  obtain ⟨n', hn'⟩ := honest_next wf pcall0 crypto codec st tr qy hn
  refine ⟨n', hn', ?_⟩
  have hinv := hI.1.1
  have hinv' := (invarLive_next wf pcall0 crypto codec st tr qy hI hq).1.1
  have hg := grows_of_inv (csPC pcall0 codec) crypto (csSt st)
    (JoinStep.csTr wf crypto codec st tr qy) src node.first.second (hinv.2.2.2 src node hn).1
  rw [← (node_join wf pcall0 crypto codec st tr qy hn hn').1] at hg
  unfold commitHeight at hch
  cases hx : node.first.second.commitQC with
  | none => rw [hx] at hch; cases hch
  | some x =>
    rw [hx] at hch
    obtain ⟨b, hb, rfl⟩ : ∃ b, HotStuffBlock.blockOfValue x.2 = some b ∧ b.height = ch := by
      simpa only [Option.bind_some, Option.map_eq_some_iff] using hch
    obtain ⟨y, hy, hxy⟩ := hg.commitQC x hx
    obtain ⟨hPx, -, hCx⟩ := (hinv.2.2.2 src node hn).1.2.commitQC x hx
    obtain ⟨hPy, -, hCy⟩ := (hinv'.2.2.2 src n' hn').1.2.commitQC y hy
    have hgr := InvarChain.chainGrows_next wf pcall0 crypto codec st tr qy
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hPy.2.1
    have hcy : (nextState wf pcall0 crypto codec st tr qy).extra.first.first.certified
        y.1.view = some b' := hPy.2.2.trans hb'
    have hcx : (nextState wf pcall0 crypto codec st tr qy).extra.first.first.certified
        x.1.view = some b := hgr.2.1 _ _ (hPx.2.2.trans hb)
    have hext := hinv'.1.2.1 x.1.view y.1.view b' (hgr.2.2.2 _ hCx) hxy hcy
    have hh := LogFacts.extends_height hinv'.1.1 hext hcy b hcx
    refine ⟨b'.height, ?_, by omega⟩
    unfold commitHeight
    rw [hy]
    simp only [Option.bind_some]
    rw [show HotStuffBlock.blockOfValue y.2 = some b' from hb']
    rfl

end IndepFacts

end HotStuffLogServiceRestriction
