import Lib4H.Chain.KeptCtx
import Lib4H.Chain.KeptNode

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction
namespace PcommitCovers
open AbstractHotStuffView

section view
variable {P M Nonce : Type}

theorem nextNodeLocal_pcommit_cases (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    {d : NodeID} {kc : HotStuffViewAPI.Context}
    {lw : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d kc lw)
    (h : (nextNodeLocal pcall crypto codec st tr).pcommit = true) :
    st.node.pcommit = true ∨
    (NotStopped st.node kc ∧ (∃ cr src msg ps, lw = .message cr src msg ps) ∧
      (nextNodeLocal pcall crypto codec st tr).vcsent = st.node.vcsent) := by
  generalize hx : nextNodeLocal pcall crypto codec st tr = x at h ⊢
  unfold nextNodeLocal at hx
  rw [hb] at hx
  simp only at hx
  generalize EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ d kc lw) = evt at hx
  split_ifs at hx with h1 h2 h3 h4 h5 h6
  all_goals try (left; subst hx; (try split at h) <;> simpa using h)
  all_goals
    right
    subst hx
    refine ⟨by simpa using h, ?_, rfl⟩
    cases lw with
    | message cr src msg ps => exact ⟨cr, src, msg, ps, rfl⟩
    | _ => exfalso; simp_all

end view

theorem baseAt_other {C NN M : Type} (codec : Codec.Bytes (View × M))
    (d : NodeID) (c : JoinProgram.MapContext View C)
    {cr : Runtime.Time} {src : NodeID} {msg : Runtime.Message}
    {ps : List (EnumeratedNetwork.Message × NN)}
    {kmsg : View × M} (hdec : codec.dec msg = some kmsg) {x : View} (hx : kmsg.1 ≠ x) :
    JoinNetwork.baseTransitionAt (NN := NN) codec
        (.local_ d c (.message cr src msg ps)) x = .global .noop ∨
      JoinNetwork.baseTransitionAt (NN := NN) codec
        (.local_ d c (.message cr src msg ps)) x = .local_ d (c.kctx x) .interrupt := by
  unfold JoinNetwork.baseTransitionAt
  simp only [hdec, hx, if_false]
  split_ifs <;> simp

section kept
variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
open RefAssemble RefStep

theorem view_cases (st : State P) (ctr : ChildTr M P Nonce) (d : NodeID)
    (C : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : ctr.base = .local_ d C l) (n : Node) (hn : HonestNode st.nodes d n) (x : View) :
    viewNode (joinNode pcall0 crypto codec st ctr d n) x = initNode ∨
    ∃ x0, viewNode n x = x0 ∧
      (viewNode (joinNode pcall0 crypto codec st ctr d n) x = x0 ∨
        ∃ (sp : StateProxy P) (lw : EnumeratedNetwork.LocalTransition Nonce), sp.node = x0 ∧
          (JoinNetwork.transitionAt codec ctr x).base = .local_ d (C.kctx x) lw ∧
          viewNode (joinNode pcall0 crypto codec st ctr d n) x =
            nextNodeLocal (pcallAt pcall0 codec x) crypto (JoinProgram.codecAt codec x) sp
              (JoinNetwork.transitionAt codec ctr x)) := by
  cases h : joinNode pcall0 crypto codec st ctr d n x with
  | none => left; simp [viewNode, h]
  | some x' =>
    right
    obtain ⟨x0, e, hx0, -, hc⟩ :=
      RefNodeJoin.joinNode_cases_at' pcall0 crypto codec st ctr d n hn x x' h
    refine ⟨x0, by simp [viewNode, hx0], ?_⟩
    have hv : viewNode (joinNode pcall0 crypto codec st ctr d n) x = x' := by
      simp [viewNode, h]
    rw [hv]
    rcases hc with ⟨rfl, -⟩ | ⟨-, ⟨c, l', hbt⟩, rfl⟩
    · exact Or.inl rfl
    · right
      have hc' : c = C.kctx x := by
        rw [hb] at hbt
        rcases ProofStep.baseTransitionAt_local_cases codec d C l x with
            h0 | ⟨t, -, h0⟩ | ⟨_, _, _, _, _, -, -, -, h0⟩ | h0 <;>
          rw [h0] at hbt <;> cases hbt <;> rfl
      subst hc'
      exact ⟨_, l', rfl, hbt, rfl⟩

theorem coversKept_of : KeptInvar.CoversKept pcall0 params crypto codec := by
  intro st tr qy hP
  obtain ⟨hI, hqv, hA⟩ := hP
  have hcov := hI.2.2.2.2.covers
  have hlive : ∀ w, (st.extra w).isSome = true := fun w => (hI.2.2.2.1 w).1
  intro id n' w hn' hpc
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at hn'
    exact hcov id n' w hn' hpc
  | local_ d ctx l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hn'
    obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' hn'
    by_cases hd : id = d
    swap
    · have hd' : ∀ d' c l', (rTr crypto codec tr qy).base = .local_ d' c l' → id ≠ d' := by
        intro d' c l' h'
        cases qy with
        | none => rw [Bridge.rTr_base_local_none crypto codec hb] at h'; cases h'; exact hd
        | some q => rw [Bridge.rTr_base_local crypto codec q hb] at h'; cases h'; exact hd
      have hje : joinNode pcall0 crypto codec st (rTr crypto codec tr qy) id n = n :=
        joinNode_eq_of_not_dest pcall0 crypto codec st _ id n hlive hd'
      rw [hje] at hpc ⊢
      exact hcov id n w hn hpc
    subst hd
    have hid : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hn).1
    have hsome : (st.nodes[id]!).isSome = true := by
      rw [getElem!_pos st.nodes id hid, (List.getElem?_eq_some_iff.mp hn).2]; rfl
    have hqv' := hqv
    rw [hb] at hqv'
    obtain ⟨hiff, -⟩ := hqv'
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp (hiff.mp ⟨hid, hsome⟩)
    simp only [aCond, ProofBuilder.ContextStepAt, AbstractChain.contextStep,
      AbstractChain.ContextStep, hb] at hA
    have hN : (ProofBuilder.semiInterpretStateExtra codec
        (refinement pcall0 params crypto).refst
        (refinement pcall0 params crypto).refn st).nodes =
        st.nodes.map (Option.map interpretNode) :=
      istate_nodes codec st
    rw [hN] at hA
    obtain ⟨-, -, -, -, -, -, hS7, hS8⟩ := hA (interpretNode n) (KeptCtx.honest_interpret hn)
    have hctr := Bridge.rTr_base_local crypto codec q hb
    have hkc : ∀ x, ((ChainImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).kctx x).getPrepareCertificate
          () = ctx.prepareQC () ∧
        ((ChainImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).kctx x).left () =
          decide (ctx.curView () > x) := fun x => by
      rw [ProofStep.context_kctx]; exact ⟨rfl, rfl⟩
    have hVE : ∀ x, VoterEntered.VoterEnteredNode (viewNode n x) :=
      (hI.2.2.2.2.clauses id n hn).2.2.2.2.2
    have hVC := view_cases pcall0 crypto codec st _ id _ l hctr n hn
    show ((viewNode _ w).pcert).isSome = true ∧ ∀ x, w ≤ x → (viewNode _ x).vcsent = true →
      ∃ q, (viewNode _ x).payload = some q ∧ w ≤ q.1.view
    by_cases hold : (viewNode n w).pcommit = true
    ·
      obtain ⟨hp, hl⟩ := hcov id n w hn hold
      change ((viewNode n w).pcert).isSome = true at hp
      change ∀ x, w ≤ x → (viewNode n x).vcsent = true →
        ∃ q, (viewNode n x).payload = some q ∧ w ≤ q.1.view at hl
      refine ⟨?_, fun x hwx hv => ?_⟩
      · rcases hVC w with h0 | ⟨x0, hx0, h1 | ⟨sp, lw, hsp, htb, h1⟩⟩
        · rw [h0] at hpc; simp [initNode] at hpc
        · rw [h1, ← hx0]; exact hp
        · rw [h1]
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hp
          rw [ViewStep.nextNodeLocal_pcert_keep _ _ _ sp _ (c := c) (by rw [hsp, ← hx0, hc])]
          rfl
      · rcases hVC x with h0 | ⟨x0, hx0, h1 | ⟨sp, lw, hsp, htb, h1⟩⟩
        · rw [h0] at hv; simp [initNode] at hv
        · rw [h1, ← hx0] at hv ⊢; exact hl x hwx hv
        · rw [h1] at hv ⊢
          rcases VoterEntered.nextNodeLocal_vcsent_cases _ _ _ sp _ htb with
              ⟨hv1, hp1⟩ | ⟨-, -, hp1, -, -⟩
          · rw [hv1, hsp, ← hx0] at hv
            rw [hp1, hsp, ← hx0]; exact hl x hwx hv
          · rw [hp1, (hkc x).1]
            exact hS7 w (Or.inl hp)
    ·
      rcases hVC w with h0 | ⟨x0, hx0, h1 | ⟨sp, lw, hsp, htb, h1⟩⟩
      · rw [h0] at hpc; simp [initNode] at hpc
      · rw [h1, ← hx0] at hpc; exact absurd hpc hold
      rw [h1] at hpc
      rcases nextNodeLocal_pcommit_cases _ _ _ sp _ htb hpc with h2 |
          ⟨⟨hnv, hnl⟩, ⟨cr, src, msg, ps, hlw⟩, hvs⟩
      · rw [hsp, ← hx0] at h2; exact absurd h2 hold
      rw [(hkc w).2] at hnl
      have hcw : ctx.curView () ≤ w := by
        simp only [decide_eq_true_eq] at hnl; exact Nat.le_of_not_lt hnl
      refine ⟨by
        rw [h1]
        exact ViewStep.nextNodeLocal_pcommitCerted _ _ _ sp _
          (fun h => absurd (by rw [hsp, ← hx0] at h; exact h) hold) hpc, fun x hwx hv => ?_⟩
      exfalso
      have hbw : JoinNetwork.baseTransitionAt codec (rTr crypto codec tr (some q)).base w =
          .local_ id _ lw := htb
      rw [hctr] at hbw
      obtain ⟨kmsg, hdec, hkw, hl⟩ : ∃ kmsg, codec.dec msg = some kmsg ∧ kmsg.1 = w ∧
          l = .message cr src msg ps := by
        rcases ProofStep.baseTransitionAt_local_cases codec id
            (ChainImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx) l w with
            h0 | ⟨t, hl0, h0⟩ | ⟨cr', src', msg', ps', km, hl0, hd0, hk0, h0⟩ | h0
        · rw [h0] at hbw; cases hbw
        · rw [h0, hlw] at hbw; cases hbw
        · rw [h0, hlw, hl0] at hbw
          cases hbw
          exact ⟨km, hd0, hk0, hl0⟩
        · rw [h0, hlw] at hbw; cases hbw
      have hpre : (viewNode n x).vcsent = true := by
        rcases hVC x with h0 | ⟨x0', hx0', h1' | ⟨sp', lw', hsp', htb', h1'⟩⟩
        · rw [h0] at hv; simp [initNode] at hv
        · rw [h1'] at hv; rw [hx0']; exact hv
        · rw [h1'] at hv
          rcases VoterEntered.nextNodeLocal_vcsent_cases _ _ _ sp' _ htb' with
              ⟨hv1, -⟩ | ⟨-, -, -, -, hli⟩
          · rw [hv1, hsp'] at hv; rw [hx0']; exact hv
          · by_cases hxw : x = w
            · subst hxw
              rw [h1] at h1'
              rw [← h1', hvs, hsp, ← hx0] at hv
              rw [hsp, ← hx0] at hnv
              exact absurd hv hnv
            · have hbx : JoinNetwork.baseTransitionAt codec
                  (rTr crypto codec tr (some q)).base x = .local_ id _ lw' := htb'
              rw [hctr, hl] at hbx
              rcases baseAt_other codec id _ hdec (x := x) (by rw [hkw]; exact Ne.symm hxw) with
                  h0 | h0
              · rw [h0] at hbx; cases hbx
              · rw [h0] at hbx; cases hbx; exact absurd rfl hli
      have hx : w < x := by
        rcases Nat.lt_or_eq_of_le hwx with h | h
        · exact h
        · subst h
          rw [hx0] at hpre
          rw [hsp] at hnv
          exact absurd hpre hnv
      have he := (hVE x).2.2 hpre
      have := hS8 x he
      exact Nat.lt_irrefl w (Nat.lt_of_lt_of_le hx (Nat.le_trans this hcw))

noncomputable def pcVoters (nodes : List (Option Node)) (u : View) : List Bool :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && (viewNode nodes[i].get! u).pcommit)

theorem pcVoters_majority (nodes : List (Option Node)) (v : View)
    (h : (AbstractHotStuffView.computePrecommitSend (viewNodes nodes v)).isSome) :
    Quorum.majority (Partition.count (EnumeratedNetwork.honestNodes nodes))
      (Partition.count (pcVoters nodes v)) = true := by
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp h
  let ns := viewNodes nodes v
  let sends := AbstractHotStuffView.nodesPrecommitSends ns
  have hsl : sends.length = ns.length := by
    simp [sends, AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen]
  have hnl : ns.length = nodes.length := by simp [ns, viewNodes]
  obtain ⟨i, hi, hsome, hmaj, n, hn, hf⟩ :=
    honestMajority_found ns sends hsl
      (fun (n : AbstractHotStuffView.Node) =>
        if n.pcommit = true then n.pcert.map (·.2) else none) val
      (by unfold AbstractHotStuffView.computePrecommitSend at hval; exact hval)
  rw [honestNodes_viewNodes] at hmaj
  apply Quorum.majority_monotonic _ _ _ _ hmaj
  apply Partition.less_eq
  rw [Partition.sub_iff]
  refine ⟨by simp [SpecLibrary.seqMatch, pcVoters, Dafny.Seq.gen, hsl, hnl], ?_⟩
  intro j h1 h2 hj
  have hjl : j < sends.length := by
    simp [SpecLibrary.seqMatch, Dafny.Seq.gen] at h1; exact h1
  have hj2 : sends[j] = sends[i] := by
    simpa [SpecLibrary.seqMatch, Dafny.Seq.gen] using hj
  have hjs : (sends[j]).isSome = true := by rw [hj2]; exact hsome
  have key : ∀ (o : Option Node),
      (o.isSome = true ∧
          ((o.map fun (n : Node) => (n v).getD
            AbstractHotStuffView.initNode).get!).pcert.isSome = true ∧
          ((o.map fun (n : Node) => (n v).getD
            AbstractHotStuffView.initNode).get!).pcommit = true) →
        (o.isSome && (viewNode o.get! v).pcommit) = true := by
    intro o hd
    cases o with
    | none => simp at hd
    | some m =>
      simp only [Option.map_some, Option.get!_some] at hd
      simp [viewNode, hd.2.2]
  simp [sends, AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen, ns,
    viewNodes] at hjs
  simp only [pcVoters, Dafny.Seq.gen, List.getElem_ofFn]
  exact key _ hjs

theorem count_le_of_imp' : ∀ (a b : List Bool) (hl : a.length = b.length),
    (∀ i (hi : i < a.length), a[i] = true → b[i]'(hl ▸ hi) = true) →
    Partition.count a ≤ Partition.count b
  | [], _, _, _ => by simp [Partition.count_nil]
  | x :: a, [], hl, _ => by simp at hl
  | x :: a, y :: b, hl, h => by
    have ih := count_le_of_imp' a b (by simpa using hl)
      (fun i hi hx => by
        have := h (i + 1) (by simpa using hi) (by simpa using hx)
        simpa using this)
    have h0' : x = true → y = true := fun hx => by simpa using h (0) (by simp) (by simpa using hx)
    simp only [Partition.count_cons]
    rcases x with _ | _ <;> rcases y with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · exact absurd (h0' rfl) (by decide)
    · simp only [↓reduceIte]; omega

theorem precommitVotersKept_of (hkept : RefAssemble.InvarKept pcall0 params crypto codec) :
    KeptExtra.PrecommitVotersKept pcall0 params crypto codec := by
  intro st tr q d c l n hP hb _ u _ hpre
  have hI' := hkept st tr q hP
  have hcov' := hI'.2.2.2.2.covers
  have hmaj := pcVoters_majority _ u hpre
  have hnodes := Bridge.nextState_nodes_local pcall0 crypto codec st q hb
  rw [hnodes] at hmaj
  rw [joinNodes_honest] at hmaj
  unfold AbstractChain.PrecommitVotersOk
  have hlenN : (ProofBuilder.nextNodes (AbstractChain.nextNode (interpretPrivateCall pcall0 codec)
      crypto) (RefStep.ast st) (RefExtra.absTr pcall0 crypto codec st
        (nextState pcall0 crypto codec st tr q) tr)).length = st.nodes.length := by
    simp [ProofBuilder.nextNodes, Dafny.Seq.gen, RefStep.ast]
  have hhonN : EnumeratedNetwork.honestNodes (ProofBuilder.nextNodes
      (AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto) (RefStep.ast st)
      (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr q) tr)) =
      EnumeratedNetwork.honestNodes st.nodes := by
    apply List.ext_getElem
    · simp [EnumeratedNetwork.honestNodes, hlenN]
    · intro i h1 h2
      simp only [EnumeratedNetwork.honestNodes, List.getElem_map, ProofBuilder.nextNodes,
        Dafny.Seq.gen, List.getElem_ofFn, RefStep.ast]
      have hi' : i < st.nodes.length := by simpa [EnumeratedNetwork.honestNodes] using h2
      cases h : st.nodes[i] <;> simp [h]
  rw [hhonN]
  refine Quorum.majority_monotonic _ _ _ ?_ hmaj
  refine count_le_of_imp' _ _ (by simp [pcVoters, Dafny.Seq.gen, joinNodes_length, hlenN]) ?_
  · intro i hi hv
    have hi0 : i < st.nodes.length := by simpa [pcVoters, Dafny.Seq.gen, joinNodes_length] using hi
    simp only [pcVoters, Dafny.Seq.gen, List.getElem_ofFn, Fin.getElem_fin, Bool.and_eq_true] at hv
    obtain ⟨hs, hpc⟩ := hv
    have hj := joinNodes_getElem pcall0 crypto codec st (rTr crypto codec tr q) i hi0
    cases hm : st.nodes[i] with
    | none => simp [hj, hm] at hs
    | some m =>
      have hmH : HonestNode st.nodes i m := by
        show st.nodes[i]? = some (some m); rw [List.getElem?_eq_getElem hi0, hm]
      have hpost : HonestNode (joinNodes pcall0 crypto codec st (rTr crypto codec tr q)) i
          (RefStep.joinNode pcall0 crypto codec st (rTr crypto codec tr q) i m) := by
        show (joinNodes pcall0 crypto codec st (rTr crypto codec tr q))[i]? = _
        rw [List.getElem?_eq_getElem (by rw [joinNodes_length]; exact hi0), hj, hm]; rfl
      simp only [Fin.getElem_fin, hj, hm, Option.map_some, Option.get!_some] at hpc
      have hc := hcov' i _ u (by rw [hnodes]; exact hpost) hpc
      have hcorr := KeptNode.nodeCorr pcall0 crypto codec st tr q hP.1 hP.2.1 hb i m hmH
      rw [gen_getElem]
      simp only [ProofBuilder.nextNodes, RefStep.ast, Dafny.Seq.gen, List.getElem_ofFn,
        Fin.getElem_fin, List.getElem_map, hm, Option.map_some, Option.isSome_some,
        Option.get!_some, Bool.true_and, decide_eq_true_eq]
      have hc' : AbstractChain.CoversFrom
          (interpretNode (RefStep.joinNode pcall0 crypto codec st (rTr crypto codec tr q) i m)) u :=
        hc
      rw [hcorr] at hc'
      exact hc'

end kept

end PcommitCovers
end ChainRestriction
