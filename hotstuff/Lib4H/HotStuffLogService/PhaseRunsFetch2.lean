import Lib4H.HotStuffLogService.StoreFacts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseRunsFetch2

open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
open PhaseRunsFetch JoinFacts StoreFacts

variable {M CS P1 P2 Nonce : Type}

def DecidedView (ex : AbstractChain.ExtraState P1) (n : Nat) (u : View) : Prop :=
  ∃ w bw b, ex.committed w = true ∧ ex.certified w = some bw ∧ ex.certified u = some b ∧
    AbstractChain.Extends ex.certified w bw u ∧ b.height = n

def DecidedViewUnique (ex : AbstractChain.ExtraState P1) : Prop :=
  ∀ n u u', DecidedView ex n u → DecidedView ex n u' → u = u'

noncomputable def gapPV (ex : AbstractChain.ExtraState P1) (cs : CsNode) (n : Nat) : Bool :=
  decide (cs.frontier ≤ n ∧ ¬ ∃ u, DecidedView ex n u ∧ (cs.store.get? u).isSome = true)

noncomputable def gapCountV (ex : AbstractChain.ExtraState P1) (cs : CsNode) (h : Nat) : Nat :=
  (List.range (h + 1)).countP (gapPV ex cs)

def StoreKeptV (cs cs' : CsNode) : Prop :=
  ∀ v, (cs.store.get? v).isSome = true → (cs'.store.get? v).isSome = true

theorem gapPV_imp {ex ex' : AbstractChain.ExtraState P1} {cs cs' : CsNode}
    (hf : cs.frontier ≤ cs'.frontier) (hs : StoreKeptV cs cs')
    (hd : ∀ n u, DecidedView ex n u → DecidedView ex' n u)
    (n : Nat) (h : gapPV ex' cs' n = true) : gapPV ex cs n = true := by
  unfold gapPV at *
  simp only [decide_eq_true_eq] at *
  exact ⟨Nat.le_trans hf h.1, fun ⟨u, hu, hsu⟩ => h.2 ⟨u, hd n u hu, hs u hsu⟩⟩

theorem storeKeptV_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    {src : NodeID} {node node' : Node} (hn : HonestNode st.nodes src node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src node') :
    StoreKeptV node.first.second node'.first.second := by
  intro v hv
  have hg := grows_of_inv (csPC pcall0 codec) crypto (csSt st)
    (JoinStep.csTr wf crypto codec st tr qy) src node.first.second (hinv.2.2.2 src node hn).1
  rw [← (node_join wf pcall0 crypto codec st tr qy hn hn').1] at hg
  exact hg.stored v hv

theorem decidedView_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    ∀ n u, DecidedView st.extra.first.first n u →
      DecidedView (nextState wf pcall0 crypto codec st tr qy).extra.first.first n u := by
  rw [JoinStep.chain_extra_eq]
  obtain ⟨hc, hm⟩ := nextBase_grows (chainPC pcall0 codec) crypto
    (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy)
  rintro n u ⟨w, bw, b, hw, hbw, hu, he, hh⟩
  exact ⟨w, bw, b, hm w hw, hc w bw hbw, hc u b hu, extends_mono hc he, hh⟩

def FetchedDecidedView (ex : AbstractChain.ExtraState P1) (cs : CsNode) (v : View) : Prop :=
  AbstractChainState.missing cs = some v →
  ∃ n, n ≤ StoreFacts.targetH cs ∧ cs.frontier ≤ n ∧ DecidedView ex n v ∧ cs.store.get? v = none

theorem fetchedDecidedView_of {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M CS CL P1 P2}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M CS CL)}
    {st : State P1 P2} (hinv : Invar wf pcall0 crypto codec st)
    {id : NodeID} {node : Node} (hn : HonestNode st.nodes id node) (v : View) :
    FetchedDecidedView st.extra.first.first node.first.second v := by
  intro hm
  have hI := hinv.2.2.2 id node hn
  unfold AbstractChainState.missing at hm
  cases hq : node.first.second.target with
  | none => simp [hq] at hm
  | some q =>
    obtain ⟨c, val⟩ := q
    cases hb : HotStuffBlock.blockOfValue val with
    | none => simp [hq, hb] at hm
    | some b0 =>
      simp only [hq, hb] at hm
      obtain ⟨hP, -, hPC⟩ := hI.1.2.decided.1 (c, val) hq
      have hcert : st.extra.first.first.certified c.view = some b0 := hP.2.2.trans hb
      obtain ⟨pb, hcp, hsn, ht, hlt, hext⟩ :=
        missingFrom_chain st.extra.first.first.certified node.first.second.store
          node.first.second.frontier (fun _ _ h => storeCert hI h) hinv.1.1 _ b0 c.view v
          rfl hcert hm
      refine ⟨pb.height, ?_, ht, ⟨c.view, b0, pb, hPC, hcert, hcp, hext, rfl⟩, hsn⟩
      simp [StoreFacts.targetH, hq, hb]; omega

theorem isSome_applyOptCommitted_learnQC (n : CsNode) (cv : AbstractChainState.QC)
    (o : Option (View × AbstractChainState.QC)) (b : Block)
    (hb : HotStuffBlock.blockOfValue cv.2 = some b) :
    ((AbstractChainState.applyOpt AbstractChainState.applyLearned
      (AbstractChainState.learnQC n cv) o).store.get? cv.1.view).isSome = true := by
  have G : ∀ (m : CsNode) (c : AbstractChainState.QC),
      (m.store.get? cv.1.view).isSome = true →
      ((AbstractChainState.learnQC m c).store.get? cv.1.view).isSome = true := by
    intro m c hm
    cases hbo : HotStuffBlock.blockOfValue c.2 with
    | none => simp only [AbstractChainState.learnQC, hbo]; exact hm
    | some b'' =>
      simp only [AbstractChainState.learnQC, hbo]
      by_cases hv : c.1.view = cv.1.view
      · rw [hv]; simp
      · first
        | (rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hv]; exact hm)
        | (rw [Dafny.Map.get?_insert_of_ne _ _ _ _ (Ne.symm hv)]; exact hm)
  have base : ((AbstractChainState.learnQC n cv).store.get? cv.1.view).isSome = true := by
    unfold AbstractChainState.learnQC; simp [hb]
  cases o with
  | none => exact base
  | some c =>
    show ((AbstractChainState.applyLearned _ c).store.get? cv.1.view).isSome = true
    unfold AbstractChainState.applyLearned
    rw [AbstractChainState.learnCommit_eq]
    exact G _ _ base

theorem isSome_enteredStage (m : CsNode) (bb : Bool)
    (o : Option (View × AbstractChainState.QC)) (v : View)
    (hm : (m.store.get? v).isSome = true) :
    ((if bb = true then m
      else AbstractChainState.applyOpt AbstractChainState.applyLearned m o).store.get?
        v).isSome = true := by
  split
  · exact hm
  · cases o with
    | none => exact hm
    | some c =>
      show ((AbstractChainState.applyLearned _ c).store.get? v).isSome = true
      unfold AbstractChainState.applyLearned
      rw [AbstractChainState.learnCommit_eq]
      cases hbo : HotStuffBlock.blockOfValue c.2.2 with
      | none => simp only [AbstractChainState.learnQC, hbo]; exact hm
      | some b'' =>
        simp only [AbstractChainState.learnQC, hbo]
        by_cases hv : c.2.1.view = v
        · rw [hv]; simp
        · first
          | (rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hv]; exact hm)
          | (rw [Dafny.Map.get?_insert_of_ne _ _ _ _ (Ne.symm hv)]; exact hm)

theorem fetch_stores_view {P : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) {S : AbstractChainState.State P}
    {T : AbstractChainState.Transition P Nonce} {asker holder : NodeID} {v : View}
    (hen : AbstractChainState.FetchEnabled S T asker holder v)
    (hfair : AbstractChainState.Fair pcall crypto (.fetchF asker holder v) S T)
    (cs : CsNode) :
    ((AbstractChainState.nextNodeLocal pcall crypto S T cs).store.get? v).isSome = true := by
  have hc := hfair hen
  revert hc
  unfold AbstractChainState.nextNodeLocal
  cases hb : T.base with
  | local_ d ctx l =>
    cases l with
    | message cr sr msg =>
      intro hc
      obtain ⟨_, cv, hacc, hview⟩ := hc
      simp only [hacc]
      obtain ⟨b', hb', -⟩ := acceptBlock_stored pcall ctx _ cv hacc cs
      rw [← hview, AbstractChainState.retargetF_ite_store]
      exact isSome_enteredStage _ _ _ _ (isSome_applyOptCommitted_learnQC _ cv _ _ hb')
    | _ => intro hc; simp at hc
  | global g => intro hc; simp at hc

def EdgeMsgAt {C NN : Type} (b : EnumeratedNetwork.Transition C NN) (d : NodeID) : Prop :=
  ∃ c cr s m o, b = .local_ d c (.message cr s m o)

def NotRunNotMsg {C NN : Type} (T : AbstractChainState.Transition P1 Nonce)
    (b : EnumeratedNetwork.Transition C NN) (src : NodeID) : Prop :=
  ∀ ctx l, T.base = .local_ src ctx l → ¬ ctx.runs () = true → ¬ EdgeMsgAt b src

end PhaseRunsFetch2

end HotStuffLogServiceRestriction
