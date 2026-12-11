import Lib4H.HotStuffLogService.LogStep
import Lib4H.HotStuffLogService.InvarChain

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LogFacts

section Copied

variable {P1 Nonce : Type}

variable {c : View → Option HotStuffBlock.Block}

theorem extends_height (hwf : AbstractChain.ChainWellFormed c)
    {x : View} {bx : HotStuffBlock.Block} {y : View}
    (h : AbstractChain.Extends c x bx y) :
    c x = some bx → ∀ by_, c y = some by_ → by_.height ≤ bx.height := by
  induction h with
  | refl u b =>
    intro hb by_ hy
    rw [hb] at hy; cases hy; exact Nat.le_refl _
  | parent u b p pb v hp hc _ ih =>
    intro hb by_ hy
    have hpo := hwf u b hb
    unfold AbstractChain.ParentOk at hpo
    rw [hp] at hpo
    obtain ⟨_, pb', hc', hh⟩ := hpo
    rw [hc] at hc'; cases hc'
    have := ih hc by_ hy
    omega

theorem extends_unique (hwf : AbstractChain.ChainWellFormed c)
    {x : View} {bx : HotStuffBlock.Block} {y : View}
    (h1 : AbstractChain.Extends c x bx y) :
    c x = some bx → ∀ y' by_ by', AbstractChain.Extends c x bx y' →
      c y = some by_ → c y' = some by' → by_.height = by'.height → y = y' := by
  induction h1 with
  | refl u b =>
    intro hb y' by_ by' h2 hy hy' hh
    rw [hb] at hy; cases hy
    cases h2 with
    | refl => rfl
    | parent _ _ p pb _ hp hc h3 =>
      exfalso
      have hpo := hwf u b hb
      unfold AbstractChain.ParentOk at hpo
      rw [hp] at hpo
      obtain ⟨_, pb', hc', hh'⟩ := hpo
      rw [hc] at hc'; cases hc'
      have := extends_height hwf h3 hc by' hy'
      omega
  | parent u b p pb v hp hc h3 ih =>
    intro hb y' by_ by' h2 hy hy' hh
    cases h2 with
    | refl =>
      exfalso
      rw [hb] at hy'; cases hy'
      have hpo := hwf u b hb
      unfold AbstractChain.ParentOk at hpo
      rw [hp] at hpo
      obtain ⟨_, pb', hc', hh'⟩ := hpo
      rw [hc] at hc'; cases hc'
      have := extends_height hwf h3 hc by_ hy
      omega
    | parent _ _ p' pb' _ hp' hc' h4 =>
      rw [hp] at hp'; cases hp'
      rw [hc] at hc'; cases hc'
      exact ih hc y' by_ by' h4 hy hy' hh

theorem extends_trans {u : View} {b : HotStuffBlock.Block} {v : View}
    (h : AbstractChain.Extends c u b v) :
    ∀ bv x, c u = some b → c v = some bv → AbstractChain.Extends c v bv x →
      AbstractChain.Extends c u b x := by
  induction h with
  | refl u b =>
    intro bv x hb hv h2
    rw [hb] at hv; cases hv; exact h2
  | parent u b p pb v hp hc _ ih =>
    intro bv x _ hv h2
    exact AbstractChain.Extends.parent u b p pb x hp hc (ih bv x hc hv h2)

theorem decided_unique {P1 : Type} {ch : AbstractChain.ExtraState P1}
    (hs : ChainSafe ch) :
    ∀ n b b', DecidedBlock ch n b → DecidedBlock ch n b' → b = b' := by
  obtain ⟨hwf, hce, _⟩ := hs
  have key : ∀ w bw u b w' bw' u' b', ch.committed w = true →
      ch.certified w = some bw → ch.certified u = some b →
      AbstractChain.Extends ch.certified w bw u →
      ch.certified w' = some bw' → ch.certified u' = some b' →
      AbstractChain.Extends ch.certified w' bw' u' →
      b.height = b'.height → w ≤ w' → b = b' := by
    intro w bw u b w' bw' u' b' hw hbw hu he hbw' hu' he' hh hle
    have h1 := hce w w' bw' hw hle hbw'
    have h2 := extends_trans h1 bw u hbw' hbw he
    have := extends_unique hwf h2 hbw' u' b b' he' hu hu' hh
    subst this
    rw [hu] at hu'; cases hu'; rfl
  intro n b b' ⟨w, bw, u, hw, hbw, hu, he, hn⟩ ⟨w', bw', u', hw', hbw', hu',
    he', hn'⟩
  rcases le_total w w' with h | h
  · exact key w bw u b w' bw' u' b' hw hbw hu he hbw' hu' he' (hn.trans hn'.symm) h
  · exact (key w' bw' u' b' w bw u b hw' hbw' hu' he' hbw hu he
      (hn'.trans hn.symm) h).symm

theorem nextBase_cases (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (st : AbstractChain.State P1)
    (tr : AbstractChain.Transition P1 Nonce) :
    AbstractChain.nextBase pcall crypto st tr = st.extra ∨
    ∃ dest ctx l n, tr.base = .local_ dest ctx l ∧ HonestNode st.nodes dest n ∧
      AbstractChain.nextBase pcall crypto st tr =
        AbstractChain.nextExtra pcall crypto st tr := by
  unfold AbstractChain.nextBase
  split
  · exact Or.inl rfl
  · rename_i dest ctx l hb
    unfold ifHonest
    split
    · rename_i n hn
      exact Or.inr ⟨dest, ctx, l, n, hb, hn, rfl⟩
    · exact Or.inl rfl

theorem extends_mono {c c' : View → Option HotStuffBlock.Block}
    (hm : ∀ v b, c v = some b → c' v = some b) {u : View}
    {b : HotStuffBlock.Block} {v : View} (h : AbstractChain.Extends c u b v) :
    AbstractChain.Extends c' u b v := by
  induction h with
  | refl u b => exact .refl u b
  | parent u b p pb v hp hc _ ih => exact .parent u b p pb v hp (hm p pb hc) ih

theorem decidedBlock_mono {ch ch' : AbstractChain.ExtraState P1}
    (hcert : ∀ v b, ch.certified v = some b → ch'.certified v = some b)
    (hcom : ∀ v, ch.committed v = true → ch'.committed v = true) {n : Nat}
    {b : HotStuffBlock.Block} (h : DecidedBlock ch n b) : DecidedBlock ch' n b := by
  obtain ⟨w, bw, u, hw, hbw, hu, he, hn⟩ := h
  exact ⟨w, bw, u, hcom w hw, hcert w bw hbw, hcert u b hu,
    extends_mono hcert he, hn⟩

theorem nextBase_grows (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (st : AbstractChain.State P1)
    (tr : AbstractChain.Transition P1 Nonce) :
    (∀ v b, st.extra.certified v = some b →
      (AbstractChain.nextBase pcall crypto st tr).certified v = some b) ∧
    (∀ v, st.extra.committed v = true →
      (AbstractChain.nextBase pcall crypto st tr).committed v = true) := by
  rcases nextBase_cases pcall crypto st tr with he | ⟨_, _, _, _, _, _, he⟩
  · rw [he]; exact ⟨fun _ _ h => h, fun _ h => h⟩
  · rw [he]
    refine ⟨fun v b h => ?_, fun v h => ?_⟩
    · exact AbstractChain.nextExtra_certified_keep pcall crypto st tr v b h
    · simp [AbstractChain.nextExtra, h]

theorem decidedBlock_isSome {ch : AbstractChain.ExtraState P1} {n : Nat} :
    (decidedBlock ch n).isSome = true ↔ ∃ b, DecidedBlock ch n b := by
  unfold decidedBlock
  by_cases h : ∃ b, DecidedBlock ch n b
  · simp [h]
  · simp [h]

end Copied

theorem next_honest_fwd {E T N C Nonce : Type}
    (tickOk : ProofBuilder.AbstractState E N → Prop)
    (ne : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → E)
    (nn : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (st : ProofBuilder.AbstractState E N)
    (tr : AbstractNetwork.Transition C Nonce T) {id : NodeID} {n : N}
    (h : HonestNode st.nodes id n) :
    HonestNode (ProofBuilder.next tickOk ne nn st tr).nodes id n ∨
      HonestNode (ProofBuilder.next tickOk ne nn st tr).nodes id
        (nn st tr id n) := by
  unfold ProofBuilder.next
  split_ifs
  · exact Or.inl h
  · rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · cases g <;> exact Or.inl h
    · right
      simp only
      have hl : id < st.nodes.length := HonestNode.lt h
      have hg : st.nodes[id] = some n := by
        unfold HonestNode at h
        rw [List.getElem?_eq_getElem hl] at h
        exact Option.some.inj h
      unfold HonestNode
      simp only [ProofBuilder.nextNodes, Dafny.Seq.gen, List.getElem?_ofFn]
      rw [dif_pos hl]
      simp [hg]

theorem next_global_nodes {E T N C Nonce : Type}
    (tickOk : ProofBuilder.AbstractState E N → Prop)
    (ne : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → E)
    (nn : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (st : ProofBuilder.AbstractState E N)
    (tr : AbstractNetwork.Transition C Nonce T) {g : _}
    (hg : tr.base = .global g) :
    (ProofBuilder.next tickOk ne nn st tr).nodes = st.nodes := by
  rcases tr with ⟨base, abs⟩
  simp only at hg
  subst hg
  unfold ProofBuilder.next
  split_ifs
  · rfl
  · cases g <;> rfl

theorem honest_unique {T : Type} {nodes : List (Option T)} {id : NodeID}
    {a b : T} (ha : HonestNode nodes id a) (hb : HonestNode nodes id b) :
    a = b := by
  unfold HonestNode at ha hb
  rw [ha] at hb
  exact Option.some.inj (Option.some.inj hb)

theorem foldl_frontier_attained (l : List (Option Node)) (acc : Nat) :
    l.foldl (fun m o => match o with
      | some n => max m n.first.second.frontier
      | none => m) acc = acc ∨
    ∃ n, some n ∈ l ∧ n.first.second.frontier = l.foldl (fun m o => match o with
      | some n => max m n.first.second.frontier
      | none => m) acc := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons o l ih =>
    simp only [List.foldl_cons]
    cases o with
    | none =>
      rcases ih acc with h | ⟨n, hn, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨n, List.mem_cons_of_mem _ hn, h⟩
    | some n =>
      simp only
      rcases ih (max acc n.first.second.frontier) with h | ⟨n', hn', h⟩
      · rw [h]
        rcases Nat.le_total acc n.first.second.frontier with hle | hle
        · exact Or.inr ⟨n, List.mem_cons_self .., (Nat.max_eq_right hle).symm⟩
        · exact Or.inl (Nat.max_eq_left hle)
      · exact Or.inr ⟨n', List.mem_cons_of_mem _ hn', h⟩

theorem foldl_frontier_le (l : List (Option Node)) (acc k : Nat)
    (hacc : acc ≤ k) (h : ∀ n, some n ∈ l → n.first.second.frontier ≤ k) :
    l.foldl (fun m o => match o with
      | some n => max m n.first.second.frontier
      | none => m) acc ≤ k := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons o l ih =>
    simp only [List.foldl_cons]
    apply ih
    · cases o with
      | none => exact hacc
      | some n => exact Nat.max_le.2 ⟨hacc, h n List.mem_cons_self⟩
    · intro n hn; exact h n (List.mem_cons_of_mem _ hn)

theorem frontierMax_attained (nodes : List (Option Node)) :
    frontierMax nodes = 0 ∨
    ∃ id n, HonestNode nodes id n ∧
      n.first.second.frontier = frontierMax nodes := by
  rcases foldl_frontier_attained nodes 0 with h | ⟨n, hn, h⟩
  · exact Or.inl h
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hn
    exact Or.inr ⟨i, n, hi, h⟩

theorem frontierMax_le (nodes : List (Option Node)) (k : Nat)
    (h : ∀ id n, HonestNode nodes id n → n.first.second.frontier ≤ k) :
    frontierMax nodes ≤ k := by
  refine foldl_frontier_le nodes 0 k (Nat.zero_le _) (fun n hn => ?_)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hn
  exact h i n hi

variable {M CS P1 P2 Nonce : Type}

noncomputable def innerTr (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :=
  AbstractProtocol2Sum.transition1 codec
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0 st (rTr wf crypto codec tr qy)

noncomputable def chainTr (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    AbstractChain.Transition P1 Nonce :=
  AbstractProtocol2Sum.transition1 (AbstractProtocol2Sum.codec1 codec)
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0.first (AbstractProtocol2Sum.state1 st)
    (innerTr wf crypto codec st tr qy)

noncomputable def csTr (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    AbstractChainState.Transition P2 Nonce :=
  AbstractProtocol2Sum.transition2 (AbstractProtocol2Sum.codec1 codec)
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0.first (AbstractProtocol2Sum.state1 st)
    (innerTr wf crypto codec st tr qy)

theorem chain_extra_eq (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    (nextState wf pcall0 crypto codec st tr qy).extra.first.first =
        st.extra.first.first ∨
    (nextState wf pcall0 crypto codec st tr qy).extra.first.first =
        AbstractChain.nextBase (chainPC pcall0 codec) crypto (chainSt st)
          (chainTr wf crypto codec st tr qy) := by
  rcases InvarChain.nextState_extra_cases wf pcall0 crypto codec st tr qy with
    e | e
  · exact Or.inl (by rw [e])
  · exact Or.inr (by rw [e]; rfl)

theorem rTr_local (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) {d : NodeID} {C : Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : (rTr (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      wf crypto codec tr qy).base = .local_ d C l) :
    ∃ trctx, tr.base = .local_ d trctx l := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d', trctx, l0⟩
  · simp [rTr, ProofBuilder.restrictTransition] at h
  · simp only [rTr, ProofBuilder.restrictTransition] at h
    cases h
    exact ⟨trctx, rfl⟩

def HonestStep (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) : Prop :=
  ∃ d trctx l node q, tr.base = .local_ d trctx l ∧ HonestNode st.nodes d node ∧
    qy = some q

abbrev QV (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) : Prop :=
  ProofBuilder.QueryValidity crypto codec
    ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy

theorem honestStep_of_rTr (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : QV pcall0 crypto codec st tr qy) {d : NodeID} {C : Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : (rTr (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      wf crypto codec tr qy).base = .local_ d C l) {N : Node}
    (hN : HonestNode st.nodes d N) :
    ∃ trctx q, tr.base = .local_ d trctx l ∧ qy = some q := by
  obtain ⟨trctx, htb⟩ := rTr_local wf crypto codec tr qy h
  have hs := hqv.1.1 (by rw [htb]; exact ⟨HonestNode.lt hN, HonestNode.isSome hN⟩)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨trctx, q, htb, hq⟩

theorem hglob_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (value : ViewProof → ProtocolDefinitions.Value) (g : _)
    (hg : tr.base = .global g) :
    logOf value (nextState wf pcall0 crypto codec st tr qy) = logOf value st := by
  have hn : (nextState wf pcall0 crypto codec st tr qy).nodes = st.nodes :=
    next_global_nodes _ _ _ st _ (show (rTr wf crypto codec tr qy).base = _ by
      rcases tr with ⟨base, abs⟩
      simp only at hg; subst hg
      rfl)
  have hc : (nextState wf pcall0 crypto codec st tr qy).extra.first.first =
      st.extra.first.first := by
    rcases chain_extra_eq wf pcall0 crypto codec st tr qy with e | e
    · exact e
    · rw [e]
      have : (chainTr wf crypto codec st tr qy).base = .global g := by
        rcases tr with ⟨base, abs⟩
        simp only at hg; subst hg
        rfl
      unfold AbstractChain.nextBase
      rw [this]
      rfl
  unfold logOf
  rw [hn, hc]

theorem chain_grows (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    (∀ v b, st.extra.first.first.certified v = some b →
      (nextState wf pcall0 crypto codec st tr qy).extra.first.first.certified v =
        some b) ∧
    (∀ v, st.extra.first.first.committed v = true →
      (nextState wf pcall0 crypto codec st tr qy).extra.first.first.committed v =
        true) := by
  rcases chain_extra_eq wf pcall0 crypto codec st tr qy with e | e
  · rw [e]; exact ⟨fun _ _ h => h, fun _ h => h⟩
  · rw [e]
    exact nextBase_grows (chainPC pcall0 codec) crypto (chainSt st)
      (chainTr wf crypto codec st tr qy)

theorem hstab_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    ∀ n b, DecidedBlock st.extra.first.first n b →
      DecidedBlock (nextState wf pcall0 crypto codec st tr qy).extra.first.first
        n b := by
  obtain ⟨h1, h2⟩ := chain_grows wf pcall0 crypto codec st tr qy
  exact fun n b h => decidedBlock_mono h1 h2 h

theorem huniq_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) :
    let ch' := (nextState wf pcall0 crypto codec st tr qy).extra.first.first
    ∀ n b b', DecidedBlock ch' n b → DecidedBlock ch' n b' → b = b' :=
  decided_unique (InvarChain.chainSafe_next_of_invar wf pcall0 crypto codec st tr
    qy hinv)

theorem hbelow_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2) (hinv : Invar wf pcall0 crypto codec st) :
    ∀ n, n < frontierMax st.nodes →
      (decidedBlock st.extra.first.first n).isSome = true := by
  intro n hn
  rcases frontierMax_attained st.nodes with h0 | ⟨id, node, hnode, hf⟩
  · rw [h0] at hn; exact absurd hn (Nat.not_lt_zero _)
  · exact (hinv.2.2.2 id node hnode).2.2.2.2.2.1.1 n (by rw [hf]; exact hn)

theorem cs_nextNode_frontier {P2' Nonce' : Type}
    (cspc : AbstractChainState.PrivateCall) (crypto : Cryptosystem Nonce')
    (S : AbstractChainState.State P2') (T : AbstractChainState.Transition P2' Nonce')
    (id : NodeID) (nd : AbstractChainState.Node) :
    (AbstractChainState.nextNode cspc crypto S T id nd).frontier = nd.frontier ∨
    ∃ ctx l, T.base = .local_ id ctx l ∧
      (AbstractChainState.nextNode cspc crypto S T id nd).frontier =
        if (if ctx.runs () then AbstractChainState.nowDecided nd
            (EnumeratedNetwork.transitionEvent crypto T.base)
            (ctx.committed ()) else none).isSome then nd.frontier + 1
        else nd.frontier := by
  cases hb : T.base with
  | global g => left; simp [AbstractChainState.nextNode, hb]
  | local_ d c l =>
    by_cases hid : id = d
    · subst hid
      right
      refine ⟨c, l, rfl, ?_⟩
      have e : AbstractChainState.nextNode cspc crypto S T id nd =
          AbstractChainState.nextNodeLocal cspc crypto S T nd := by
        simp [AbstractChainState.nextNode, hb]
      rw [e, AbstractChainState.nextNodeLocal_frontier cspc crypto S T nd id c l hb,
        hb]
    · left; simp [AbstractChainState.nextNode, hb, hid]

theorem nowDecided_lstep {NN A B : Type} (crypto : Cryptosystem NN)
    {l' l : EnumeratedNetwork.LocalTransition NN} (h : InvarChain.LStep l' l)
    (d d' : NodeID) (c : A) (c' : B) (nd : AbstractChainState.Node)
    (x : Option (View × AbstractChainState.QC)) :
    AbstractChainState.nowDecided nd
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l')) x =
      AbstractChainState.nowDecided nd
        (EnumeratedNetwork.transitionEvent crypto (.local_ d' c' l)) x := by
  rcases h with rfl | ⟨rfl, cr, s, m, p, rfl⟩
  · cases l' <;> rfl
  · rfl

theorem post_frontier (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) (hqv : QV pcall0 crypto codec st tr qy)
    {id : NodeID} {node' : Node}
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id node') :
    ∃ node, HonestNode st.nodes id node ∧
      (node'.first.second.frontier = node.first.second.frontier ∨
       (node'.first.second.frontier = node.first.second.frontier + 1 ∧
        (∃ b, DecidedBlock st.extra.first.first node.first.second.frontier b) ∧
        HonestStep st tr qy)) := by
  obtain ⟨n, hn, hcase⟩ := InvarChain.next_honest_cases _ _ _ st _ hn'
  refine ⟨n, hn, ?_⟩
  rcases hcase with e | ⟨_, e⟩
  · subst e; exact Or.inl rfl
  subst e
  rcases cs_nextNode_frontier (csPC pcall0 codec) crypto (csSt st)
      (csTr wf crypto codec st tr qy) id n.first.second with e | ⟨ctx, l2, hb2, e⟩
  · exact Or.inl e
  obtain ⟨C1, l1, hb1, hc1, hl21⟩ :=
    InvarChain.transition2_ctx _ _ _ _ hb2 (honest_nodes1 hn)
  obtain ⟨C, l0, hb0, hc0, hl10⟩ := InvarChain.transition1_ctx _ _ _ _ hb1 hn
  obtain ⟨trctx, q, htb, rfl⟩ :=
    honestStep_of_rTr wf pcall0 crypto codec st tr qy hqv hb0 hn
  obtain ⟨trctx', htb', hC⟩ := InvarChain.rTr_ctx wf crypto codec tr q hb0
  rw [htb] at htb'
  cases htb'
  have hstep : HonestStep st tr (some q) := ⟨id, trctx, l0, n, q, htb, hn, rfl⟩
  have hQ := hqv.2 q rfl
  rw [htb] at hQ
  generalize hevt : EnumeratedNetwork.transitionEvent crypto
    (EnumeratedNetwork.Transition.local_ (Context := ReplicatedLogServiceAPI.Context)
      id trctx l0) = evt at hQ hC
  obtain ⟨⟨hqch, hqcs⟩, hqcl⟩ := hQ
  have hcs : AbstractChainState.QueryValidHelper evt q.first.second
      n.first.second := by
    have h : AbstractChainState.QueryValid (csSt st) id evt q.first.second := hqcs
    unfold AbstractChainState.QueryValid at h
    rwa [ifHonest_of_honestNode (show HonestNode (csSt st).nodes id n.first.second
      from honest_nodes2 (honest_nodes1 hn))] at h
  have hcl : AbstractRClients.QueryValidHelper (clSt st) id q.second
      n.second := by
    have h : AbstractRClients.QueryValid (clPC pcall0 codec) (clCodec codec)
        (clSt st) id q.second := hqcl
    unfold AbstractRClients.QueryValid at h
    rw [ifHonest_of_honestNode (show HonestNode (clSt st).nodes id n.second
      from honest_nodes2 hn)] at h
    exact h.1
  have hch : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) id evt
      q.first.first := hqch
  have hcommit := (hch.1 n.first.first (honest_nodes1 (honest_nodes1 hn))).1
  have hsec : AbstractChain.CheckAnySecure (chainPC pcall0 codec) (chainSt st) :=
    hch.2.2.2.2.1
  have hnd : AbstractChainState.nowDecided n.first.second
      (EnumeratedNetwork.transitionEvent crypto (csTr wf crypto codec st tr (some q)).base)
      (ctx.committed ()) =
      AbstractChainState.nowDecided n.first.second evt
        (HotStuffLogServiceImplementation.readings wf codec evt q
          trctx.checkRequest).committed := by
    rw [hb2, nowDecided_lstep crypto (hl21.trans hl10) id id ctx trctx, hevt, hc1,
      hc0, hC]
    rfl
  have hrun : ctx.runs () = HotStuffLogServiceImplementation.run evt := by
    rw [hc1, hc0, hC, htb, hevt]; rfl
  rw [hnd, hrun] at e
  by_cases hd : HotStuffLogServiceImplementation.run evt = true ∧
      (AbstractChainState.nowDecided n.first.second evt
      (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).committed).isSome = true
  · rw [if_pos hd.1, if_pos hd.2] at e
    refine Or.inr ⟨e, ?_, hstep⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hd.2
    have hdec := decision_eq wf codec evt q trctx.checkRequest
      (chainPC pcall0 codec) (chainSt st) (clSt st) id n hcommit hcs hcl
    have hr : (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).decision =
        some (x.1, HotStuffBlock.valueOf x.2 q.second.requestValue) := by
      show (if HotStuffLogServiceImplementation.run evt then
        (q.first.second.nowDecided
        (HotStuffLogServiceImplementation.readings wf codec evt q
          trctx.checkRequest).committed).map
          _ else none) = _
      rw [if_pos hd.1, hcs.2.2.2.2.2.2.2.1, hx]
      rfl
    rw [hr] at hdec
    obtain ⟨hfr, b, hb, _⟩ := decision_decided wf (chainPC pcall0 codec)
      (chainSt st) hsec n id evt trctx.checkRequest
      (hinv.2.2.2 id n hn).1 hdec.symm
    rw [hfr] at hb
    exact ⟨b, hb⟩
  · rw [if_neg (by intro h; split at h <;> simp_all)] at e
    exact Or.inl e

theorem nextState_eq (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    nextState wf pcall0 crypto codec st tr qy =
      ProofBuilder.next
        (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).Tickp
        ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).extra' crypto codec pcall0)
        ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).node' crypto codec pcall0) st
        (rTr wf crypto codec tr qy) := rfl

theorem frontier_fwd (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) (hqv : QV pcall0 crypto codec st tr qy)
    {id : NodeID} {node : Node} (hn : HonestNode st.nodes id node) :
    ∃ node', HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id node' ∧
      node.first.second.frontier ≤ node'.first.second.frontier := by
  have hfwd : ∃ node', HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes
      id node' := by
    rw [nextState_eq]
    rcases next_honest_fwd _ _ _ st _ hn with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨node', hn'⟩ := hfwd
  refine ⟨node', hn', ?_⟩
  obtain ⟨m, hm, hc⟩ := post_frontier wf pcall0 crypto codec st tr qy hinv hqv hn'
  rw [honest_unique hn hm]
  rcases hc with e | ⟨e, _⟩ <;> omega

theorem hfm0_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) (hqv : QV pcall0 crypto codec st tr qy) :
    frontierMax st.nodes ≤
      frontierMax (nextState wf pcall0 crypto codec st tr qy).nodes := by
  rcases frontierMax_attained st.nodes with h0 | ⟨id, n, hn, hf⟩
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨n', hn', hle⟩ := frontier_fwd wf pcall0 crypto codec st tr qy hinv hqv hn
    rw [← hf]
    exact Nat.le_trans hle (frontier_le_max hn')

theorem hfm1_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) (hqv : QV pcall0 crypto codec st tr qy) :
    frontierMax (nextState wf pcall0 crypto codec st tr qy).nodes ≤
      frontierMax st.nodes + 1 := by
  apply frontierMax_le
  intro id n' hn'
  obtain ⟨n, hn, hc⟩ := post_frontier wf pcall0 crypto codec st tr qy hinv hqv hn'
  have := frontier_le_max hn
  rcases hc with e | ⟨e, _⟩ <;> omega

theorem hfm2_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) (hqv : QV pcall0 crypto codec st tr qy) :
    frontierMax (nextState wf pcall0 crypto codec st tr qy).nodes =
        frontierMax st.nodes + 1 →
      (decidedBlock st.extra.first.first (frontierMax st.nodes)).isSome = true := by
  intro hr
  rcases frontierMax_attained (nextState wf pcall0 crypto codec st tr qy).nodes with
    h0 | ⟨id, n', hn', hf⟩
  · rw [h0] at hr; omega
  · obtain ⟨n, hn, hc⟩ := post_frontier wf pcall0 crypto codec st tr qy hinv hqv hn'
    have hle := frontier_le_max hn
    rcases hc with e | ⟨e, ⟨b, hb⟩, _⟩
    · omega
    · have hfe : n.first.second.frontier = frontierMax st.nodes := by omega
      rw [hfe] at hb
      exact decidedBlock_isSome.2 ⟨b, hb⟩

theorem extra_step' (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : QV pcall0 crypto codec st tr qy)
    (ast : HSLedgerLogService.State (Private P1 P2))
    (hast : ast.extra = interpretExtra pcall0 params codec st) :
    let st' := nextState wf pcall0 crypto codec st tr qy
    let atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce :=
      { base := tr.base,
        abs := interpretTransition wf pcall0 crypto codec st tr qy }
    vouchedOf st' ⊆ vouchedOf st ∪
      AbstractReplicatedLogService.checkedAt ast atr →
    vouchedValsOf st' ⊆ vouchedValsOf st ∪
      AbstractReplicatedLogService.checkedValsAt ast atr →
    HSLedgerLogService.nextCheckpoints wf
        ((interpretPrivateCall wf pcall0) codec) crypto ast atr =
      checkpointsOf st' →
    interpretExtra pcall0 params codec st' =
      HSLedgerLogService.nextBase wf ((interpretPrivateCall wf pcall0) codec)
        crypto ast atr :=
  extra_step wf pcall0 crypto codec params st tr qy ast hast
    (hstab_of wf pcall0 crypto codec st tr qy)
    (huniq_of wf pcall0 crypto codec st tr qy hinv)
    (hfm0_of wf pcall0 crypto codec st tr qy hinv hqv)
    (hfm1_of wf pcall0 crypto codec st tr qy hinv hqv)
    (hfm2_of wf pcall0 crypto codec st tr qy hinv hqv)
    (hbelow_of wf pcall0 crypto codec st hinv)
    (fun g hg => hglob_of wf pcall0 crypto codec st tr qy _ g hg)
    (by rcases InvarChain.nextState_extra_cases wf pcall0 crypto codec st tr qy
          with e | e <;> rw [e]; rfl)

end LogFacts

end HotStuffLogServiceRestriction
