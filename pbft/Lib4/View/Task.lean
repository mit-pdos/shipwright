import Lib4.View.Extra

open Runtime (NodeID Time Signature)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ViewRestriction

noncomputable def Fair {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (cparams : List (Option ViewImplementation.Parameters2))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (ctask : Task) (st : State P1 P2)
    (rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2)) :
    Prop :=
  let pcall := applyCodec pcall0 codec

  let spec1 := AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
  let spec2 := AbstractViewChangeVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
  let ctx0 : Context := { first := spec1.ctx0, second := spec2.ctx0 }

  let csend := computeCommitSend st.nodes

  let validLocal := decide (match rtr.base with
    | .local_ dest ctx _ =>
      dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
        ¬ ctx.first.checkTimedOut () = true
    | .global _ => True)

  match ctask with
  | .broadcast eb =>
    if eb.dest < st.nodes.length ∧ st.nodes[eb.dest]!.isSome = true then
      AbstractEphemeralBroadcast.FairProxy pcall.first crypto
        (AbstractProtocol2ViewChange.codec1 codec) eb st.stable
          st.nodes.length st.extra.first
        st.nodes[eb.dest]!.get!.first csend
        (AbstractProtocol2ViewChange.transition1 codec ctx0 st rtr) validLocal
    else
      True
  | .viewChange vc =>
    (spec2.Fair crypto (AbstractProtocol2ViewChange.codec2 codec)
      pcall0.second) vc (AbstractProtocol2ViewChange.state2 st)
      (AbstractProtocol2ViewChange.transition2 codec ctx0 st rtr)

theorem task_commit_noNodesTimedOut {P1 P2 : Type} (st : State P1 P2)
    (hcom : InterpretCommitting st) (hctx : InterpretContextOk st)
    (tdest : Nat) (htd : tdest < st.nodes.length)
    (hts : st.nodes[tdest]!.isSome = true)
    (hcc : st.nodes[tdest]!.get!.first.ccert.isNone = true) :
    AboutToCommit st ∧ NoNodesTimedOut st := by
  have hab : AboutToCommit st := by
    rcases hcom with hd | ha
    · have := hd tdest ⟨htd, hts⟩
      simp_all
    · exact ha
  refine ⟨hab, ?_⟩
  obtain ⟨-, -, -, hdl, hall⟩ := hab
  intro id hid hto
  obtain ⟨-, -, hvp, hlt⟩ := hto
  have hc := hall id ⟨hid.1, hid.2, hdl⟩
  simp only [hvp, ↓reduceIte] at hc
  have := hctx.2.2 hdl
  unfold Time at *
  omega

theorem task_commit_fair_transfer {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (tdest : NodeID)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args) (hF : ProofBuilder.Fair TickOk
      (Fair args.pcall0 args.cparams args.crypto args.codec)
      (.extraF (.broadcast ⟨tdest⟩)) args.st
      { base := ProofBuilder.restrictTransition
          ViewImplementation.context args.crypto
          args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs }) :
    AbstractView.Fair ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec (.commitF tdest)
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy } := by
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length =
      args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  simp only [AbstractView.Fair, AbstractView.fairHelper_old,
    ProofBuilder.semiInterpretStateExtra,
    hl, semiInterpretNodes_getElem!, Option.isSome_map]
  rintro ⟨htd, hts, hcc, hs1, hs2, hcom, hcst, hstab⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hts
  rw [hn] at hcc
  simp only [Option.map_some, Option.get!_some, interpretNodeHelper,
    Option.isNone_map] at hcc
  simp only [interpretExtra, decide_eq_true_eq] at hs1 hs2 hcom hcst
  have hico : InterpretContextOk args.st := h1.2.2.2.2.2.2
  have hn' : args.st.nodes[tdest]!.get! = n := by rw [hn]; rfl
  have hnr : ¬ n.first.retired := by
    have := (nodesInvar_cvote args.st h1.2.2.2.2.1 tdest ⟨htd, hts⟩).1
    rwa [hn'] at this
  obtain ⟨hab, hnto⟩ :=
    task_commit_noNodesTimedOut args.st hcom hico tdest htd hts
    (by rw [hn']; exact hcc)
  simp only [ProofBuilder.Fair, Fair, htd, hts, and_self, ↓reduceIte, hn'] at hF
  unfold AbstractEphemeralBroadcast.FairProxy at hF
  cases hb : args.tr.base with
  | global g =>
    simp only [hb, ProofBuilder.restrictTransition,
      AbstractProtocol2ViewChange.transition1,
      AbstractProtocol2ViewChange.wrapTransition,
        AbstractProtocol2ViewChange.lockstep1] at hF
    exact hF ⟨htd, hcc, hnr, hs1, hs2, hab.2.2.2.1, hcst, hstab, by simp⟩
  | local_ dest ctx l =>
    simp only [hb] at hF
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    swap
    · exfalso
      have hqn : args.qy = none := by
        have := h2.1; rw [hb] at this
        cases hq : args.qy with
        | none => rfl
        | some q => rw [hq] at this; exact absurd (this.mpr rfl) hv
      simp only [ProofBuilder.restrictTransition, hqn, hv,
        false_implies, decide_true, AbstractProtocol2ViewChange.transition1,
          AbstractProtocol2ViewChange.wrapTransition,
        ↓reduceIte] at hF
      generalize ({
          first :=
               AbstractEphemeralBroadcast.spec.ctx0,
          second := AbstractViewChangeVote.spec.ctx0 } : Context) = c0 at hF
      obtain ⟨l', e⟩ := lockstep1_local args.codec dest c0 l
      rw [e] at hF
      obtain ⟨-, rfl, -⟩ := hF ⟨htd, hcc, hnr, hs1, hs2, hab.2.2.2.1, hcst,
          hstab, trivial⟩
      exact hv ⟨htd, hts⟩
    obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h2
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hv.2
    have hm' : args.st.nodes[dest]!.get! = m := by rw [hm]; rfl
    obtain ⟨-, -, -, -, hNI, -⟩ := id h1
    obtain ⟨-, -, -, -, -, -, hsn, -⟩ := nodeInvar_some args.st hNI dest m hm
    have hto : q.second.checkTimedOut () = false := by
      have := ((forall_honestNode_iff_get! _ _ _).1 hV.2.1 (by
        simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hm,
          Option.map_some, ← AbstractProtocol2ViewChange.nodes2_spec]
        exact ⟨hv.1, rfl⟩)).2.2.2.1
      simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hm,
        Option.map_some, Option.get!_some] at this
      rw [this]
      simpa using hsn hnto
    obtain ⟨hvce, hebvc, -, -⟩ :=
        context_ok_persists args h1 h2 hctx dest ctx l hb hv
    simp only [ProofBuilder.restrictTransition, hq,
      AbstractProtocol2ViewChange.transition1,
      AbstractProtocol2ViewChange.wrapTransition, hv, and_self,
        ↓reduceIte] at hF
    have hF' := hF ⟨htd, hcc, hnr, hs1, hs2, hab.2.2.2.1, hcst, hstab, by
      simp [ViewImplementation.context, hto]⟩
    clear hF
    have hq3 := h2.2 q hq
    rw [hb] at hq3
    have hcor := commit_receive_transition_correspondence args.pcall0
      args.crypto args.codec args.cparams args.st dest
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
      ctx.pp.unseal_ h1 hv hq3
    simp only at hcor
    cases l with
    | interrupt => simp [AbstractProtocol2ViewChange.lockstep1] at hF'
    | timeout t => simp [AbstractProtocol2ViewChange.lockstep1] at hF'
    | message cr src msg ps =>
      simp only [AbstractProtocol2ViewChange.lockstep1] at hF'
      cases hd : args.codec.dec msg with
      | none => simp [hd] at hF'
      | some u =>
        cases u with
        | second v => simp [hd] at hF'
        | first b =>
          simp only [hd] at hF'
          obtain ⟨-, rfl, hcr⟩ := hF'
          refine ⟨rfl, ?_⟩
          rw [hn, Option.map_some, Option.get!_some]
          rw [hn'] at hcor
          exact hcor.mpr hcr

theorem reachable_task_commit {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (atask : AbstractView.Task)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (next args))
    (h4 : match atask with | .commitF _ => True | _ => False)
    (hctx : ContextStepArgs args) :
    let _pcall := applyCodec args.pcall0 args.codec
    let apcall := interpretPrivateCall args.pcall0
    let st' := next args
    let (amu, ctask) := measure_ args.codec atask args.st
    let (amu', ctask') := measure_ args.codec atask st'

    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }

    let brtr :=
      ProofBuilder.restrictTransition ViewImplementation.context args.crypto
      args.codec args.ctx0 args.qy args.tr.base
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2) :=
      { base := brtr, abs := args.tr.abs }

    AbstractView.Fair (apcall args.codec) args.crypto args.codec atask ast atr ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.cparams args.crypto args.codec) ctask
        args.st rtr ∧
      amu = amu' ∧ ctask = ctask') := by
  obtain ⟨tdest⟩ | ⟨tdest⟩ := atask
  · simp only [measure_]
    by_cases hF : ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.cparams args.crypto args.codec)
        (.extraF (.broadcast ⟨tdest⟩)) args.st
        { base := ProofBuilder.restrictTransition
            ViewImplementation.context args.crypto
            args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs }
    · exact Or.inl (task_commit_fair_transfer args tdest h1 h2 hctx hF)
    · exact Or.inr (Or.inr ⟨hF, trivial, trivial⟩)
  · exact h4.elim

theorem task_sent_sub_honest (nodes : List (Option Node)) :
    Partition.sub_ (nodesViewChangeSent nodes) (AbstractView.seqHonest nodes) =
      true := by
  rw [Partition.sub_iff]
  refine
      ⟨by simp [nodesViewChangeSent, AbstractView.seqHonest,
           EnumeratedNetwork.honestNodes], fun i h h' hi => ?_⟩
  simp only [nodesViewChangeSent, AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
    Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true, List.getElem_map] at hi ⊢
  exact hi.1

theorem task_all_honest_voted_is_majority (nodes : List (Option Node))
    (dest : NodeID) (h1 : dest < nodes.length ∧ nodes[dest]!.isSome = true)
    (h2 : SeqUtil.find (Partition.compl_ (nodesViewChangeSent nodes)
      (AbstractView.seqHonest nodes))
      = nodes.length) : MajorityViewChangeSent nodes := by
  have hsub := task_sent_sub_honest nodes
  have hlc := (Partition.compl_spec _ _).1 hsub
  have hlh : (AbstractView.seqHonest nodes).length = nodes.length := by
    simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes]
  have hnone : Partition.count (Partition.compl_ (nodesViewChangeSent nodes)
      (AbstractView.seqHonest nodes)) = 0 := by
    rw [← Partition.count_none, Partition.noneN_eq]
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hf : i < SeqUtil.find (Partition.compl_ (nodesViewChangeSent nodes)
          (AbstractView.seqHonest nodes)) := by
            rw [h2]; rw [hlc, hlh] at hi; exact hi
      simp only [List.getElem_replicate]
      exact SeqUtil.find_at _ i hf
  have hneg := (Partition.negate _ _ hsub).2
  rw [hnone] at hneg
  have hpos : Partition.count (AbstractView.seqHonest nodes) > 0 := by
    rw [Partition.count1]
    refine ⟨dest, by rw [hlh]; exact h1.1, ?_⟩
    simp only [AbstractView.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
    have := h1.2
    rwa [getElem!_pos nodes dest h1.1] at this
  simp only [MajorityViewChangeSent, Quorum.majority, decide_eq_true_eq]
  omega

theorem task_next_stable_mono {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h : args.st.stable = true) : (next args).stable = true := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at h ⊢
  cases base with
  | global g => cases g <;> simp only [next] <;> split_ifs <;> simp [h]
  | local_ d c l => simp [next, h]

theorem task_nvs_getElem! (nodes : List (Option Node)) (i : Nat) :
    (nodesViewChangeSent nodes)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.second.send.isSome) := by
  by_cases h : i < nodes.length
  · rw [getElem!_pos _ i (by simp [nodesViewChangeSent]; exact h),
        getElem!_pos nodes i h]
    simp [nodesViewChangeSent]
  · rw [getElem!_neg _ i (by simp [nodesViewChangeSent]; omega),
        getElem!_neg nodes i h]
    rfl

theorem task_send_measure {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (tdest : NodeID) (hst : args.st.stable = true)
    (hm : ¬ MajorityViewChangeSent args.st.nodes)
    (hd : tdest < args.st.nodes.length ∧ args.st.nodes[tdest]!.isSome = true) :
    let idf :=
      SeqUtil.find (Partition.compl_ (nodesViewChangeSent args.st.nodes)
      (AbstractView.seqHonest args.st.nodes))
    idf < args.st.nodes.length ∧ args.st.nodes[idf]!.isSome = true ∧
      (args.st.nodes[idf]!.get!.second.send.isSome = false) ∧
    ((∃ m, (next args).nodes[idf]! = some m ∧ m.second.send.isSome = true) →
      (measure_ args.codec (.terminateF tdest) (next args)).1 <
        (measure_ args.codec (.terminateF tdest) args.st).1) ∧
    ((measure_ args.codec (.terminateF tdest) (next args)).1 <
        (measure_ args.codec (.terminateF tdest) args.st).1 ∨
      measure_ args.codec (.terminateF tdest) args.st =
        measure_ args.codec (.terminateF tdest) (next args)) := by
  intro idf
  obtain ⟨hh, hsub', hmono⟩ := viewChange_sent_monotonic_aux args
  have hlen : (next args).nodes.length = args.st.nodes.length := by
    rw [next_nodes, nextNodes_length]
  have hst' := task_next_stable_mono args hst
  have hsub := task_sent_sub_honest args.st.nodes
  have hcl := (Partition.compl_spec _ _).1 hsub
  have hsl : (AbstractView.seqHonest args.st.nodes).length =
      args.st.nodes.length := by
    simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes]
  have hfl :=
    (SeqUtil.find_spec (Partition.compl_ (nodesViewChangeSent args.st.nodes)
    (AbstractView.seqHonest args.st.nodes))).1
  rw [hcl, hsl] at hfl
  have hidl : idf < args.st.nodes.length := by
    rcases Nat.lt_or_ge idf args.st.nodes.length with h | h
    · exact h
    · exact absurd (task_all_honest_voted_is_majority args.st.nodes tdest hd (by
        simp only [idf] at h hfl ⊢; omega)) hm
  have hfv :=
    (SeqUtil.find_spec (Partition.compl_ (nodesViewChangeSent args.st.nodes)
    (AbstractView.seqHonest args.st.nodes))).2 (by rw [hcl, hsl]; exact hidl)
  rw [← getElem!_pos] at hfv
  replace hfv : (Partition.compl_ (nodesViewChangeSent args.st.nodes)
    (AbstractView.seqHonest args.st.nodes))[idf]! = true := hfv
  rw [Partition.compl_eq hsub, getElem!_pos _ idf
    (by simp [nodesViewChangeSent, hsl]; omega),
    List.getElem_zipWith, ← getElem!_pos, ← getElem!_pos, seqHonest_getElem!,
    task_nvs_getElem!] at hfv
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.and_eq_false_iff] at hfv
  obtain ⟨hns, hhs⟩ := hfv
  have hns' : args.st.nodes[idf]!.get!.second.send.isSome = false := by
    rcases hns with h | h
    · rw [hhs] at h; cases h
    · exact h
  have hsub2 : Partition.sub_ (nodesViewChangeSent (next args).nodes)
      (AbstractView.seqHonest args.st.nodes) = true := by
    rw [← hh]; exact task_sent_sub_honest _
  have hle := Partition.find_compl_mono _ _ _ hsub' hsub hsub2
  have hcl2 := (Partition.compl_spec _ _).1 hsub2
  have hfl2 :=
    (SeqUtil.find_spec (Partition.compl_ (nodesViewChangeSent (next args).nodes)
    (AbstractView.seqHonest args.st.nodes))).1
  rw [hcl2, hsl] at hfl2
  refine ⟨hidl, hhs, hns', ?_, ?_⟩
  · rintro ⟨m, hm', hms⟩
    simp only [measure_, hst, hst', Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hm, not_false_eq_true]
    by_cases hm2 : MajorityViewChangeSent (next args).nodes
    · simp only [hm2, not_true_eq_false, ↓reduceIte]
      omega
    · simp only [hm2, not_false_eq_true, ↓reduceIte]
      rw [hh, hlen]
      have hne :
          SeqUtil.find (Partition.compl_ (nodesViewChangeSent (next args).nodes)
          (AbstractView.seqHonest args.st.nodes)) ≠ idf := by
        intro heq
        have hv := (SeqUtil.find_spec
          (Partition.compl_ (nodesViewChangeSent (next args).nodes)
          (AbstractView.seqHonest args.st.nodes))).2
            (by rw [hcl2, hsl, heq]; exact hidl)
        rw [← getElem!_pos] at hv
        rw [heq, Partition.compl_eq hsub2, getElem!_pos _ idf
          (by simp [nodesViewChangeSent, hlen, hsl]; omega),
            List.getElem_zipWith,
          ← getElem!_pos, ← getElem!_pos, task_nvs_getElem!, hm'] at hv
        simp [hms] at hv
      generalize SeqUtil.find
        (Partition.compl_ (nodesViewChangeSent (next args).nodes)
        (AbstractView.seqHonest args.st.nodes)) = b at hle hne hfl2 ⊢
      have : idf < b := lt_of_le_of_ne hle (Ne.symm hne)
      simp only [idf] at this hidl ⊢
      split_ifs; omega
  · simp only [measure_, hst, hst', Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hm, not_false_eq_true]
    by_cases hm2 : MajorityViewChangeSent (next args).nodes
    · simp only [hm2, not_true_eq_false, ↓reduceIte]
      left; omega
    · simp only [hm2, not_false_eq_true, ↓reduceIte]
      rw [hh, hlen]
      generalize SeqUtil.find
        (Partition.compl_ (nodesViewChangeSent (next args).nodes)
        (AbstractView.seqHonest args.st.nodes)) = b at hle hfl2 ⊢
      simp only [idf] at hle hidl ⊢
      generalize SeqUtil.find
        (Partition.compl_ (nodesViewChangeSent args.st.nodes)
        (AbstractView.seqHonest args.st.nodes)) = a at hle hidl ⊢
      by_cases hab : a = b
      · subst hab; exact Or.inr rfl
      · left
        have : a < b := lt_of_le_of_ne hle hab
        split_ifs <;> omega

theorem task_transition2_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (q : Query)
    (hq : args.qy = some q) :
    transition2 args.crypto args.codec args.tr args.ctx0 args.qy =
      { base := AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ dest
          (ViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ dest ctx l)) q ctx) l),
        abs := args.tr.abs.second } := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb hq ⊢
  subst hb hq
  rfl

theorem task_j_transition2_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (q : Query) (hq : args.qy = some q)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (c0 : Context) :
    AbstractProtocol2ViewChange.transition2 args.codec c0 args.st
      { base := ProofBuilder.restrictTransition
          ViewImplementation.context args.crypto
          args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs } =
      { base := AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ dest
          (ViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ dest ctx l)) q ctx) l),
        abs := args.tr.abs.second } := by
  simp only [AbstractProtocol2ViewChange.transition2,
    ProofBuilder.restrictTransition, hb, hq,
    AbstractProtocol2ViewChange.wrapTransition, hv, and_self, ↓reduceIte]

theorem task_viewChangeValidContext_nodes2 (nodes : List (Option Node))
    (c : ViewChangeVoteAPI.Context) : ViewChangeValidContext nodes c ↔
      AbstractViewChangeVote.ValidContext
        (AbstractProtocol2ViewChange.nodes2 nodes)
        c.checkPrepareCertificate c.checkViewProof := by
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec nodes
  simp only [ViewChangeValidContext, AbstractViewChangeVote.validContext_iff,
    ViewChangeValidContextAt, AbstractViewChangeVote.ValidContextAt,
      nodes2_getElem!, ← hl2]
  apply forall_congr'; intro id
  cases nodes[id]! <;> simp

theorem task_majorityViewChangeSent_nodes2 (nodes : List (Option Node)) :
    MajorityViewChangeSent nodes ↔ AbstractViewChangeVote.MajoritySent
        (AbstractProtocol2ViewChange.nodes2 nodes) := by
  unfold MajorityViewChangeSent AbstractViewChangeVote.MajoritySent
  rw [seqHonest_nodes2, nodesViewChangeSent_nodes2]

theorem task_messageReceiveOk_codec {Private Message1 Message2 : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (c1 : Codec.Bytes Message1)
    (c2 : Codec.Bytes Message2) (size : NodeID) (msent : Bool)
    (priv : Private) (node : AbstractViewChangeVote.Node)
    (snode : Option AbstractViewChangeVote.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (cc : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pf : ViewChangeVoteAPI.CheckViewProofQ)
    (hc : (c1.dec msg).isSome = (c2.dec msg).isSome) :
    AbstractViewChangeVote.MessageReceiveOk vv c1 size msent priv node snode id
        (.message msg sigs) cc pf ↔
      AbstractViewChangeVote.MessageReceiveOk vv c2 size msent
        priv node snode id (.message msg sigs) cc pf := by
  simp only [AbstractViewChangeVote.MessageReceiveOk, hc]

theorem task_receive_fair_transfer {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (tdest : NodeID)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hmaj : MajorityViewChangeSent args.st.nodes) (hF : ProofBuilder.Fair TickOk
      (Fair args.pcall0 args.cparams args.crypto args.codec)
      (.extraF (.viewChange (.receiveF tdest))) args.st
      { base := ProofBuilder.restrictTransition
          ViewImplementation.context args.crypto
          args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs }) :
    AbstractView.Fair ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec (.terminateF tdest)
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy } := by
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length =
      args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
  simp only [AbstractView.Fair, AbstractView.fairHelper_old,
    ProofBuilder.semiInterpretStateExtra,
    hl, semiInterpretNodes_getElem!, Option.isSome_map]
  rintro ⟨htd, hts, hnr, -, hstab⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hts
  rw [hn] at hnr
  simp only [Option.map_some, Option.get!_some, interpretNodeHelper] at hnr
  simp only [ProofBuilder.Fair, Fair, AbstractViewChangeVote.spec,
    AbstractViewChangeVote.Fair] at hF
  replace hF := AbstractViewChangeVote.fairHelper_receiveF_apply hF
  have hpre :
      tdest < (AbstractProtocol2ViewChange.state2 args.st).nodes.length ∧
      (AbstractProtocol2ViewChange.state2 args.st).nodes[tdest]!.isSome = true ∧
      ¬ (AbstractProtocol2ViewChange.state2 args.st).nodes[tdest]!.get!.recv =
        true ∧
      AbstractViewChangeVote.MajoritySent
        (AbstractProtocol2ViewChange.state2 args.st).nodes ∧
      (AbstractProtocol2ViewChange.state2 args.st).stable = true := by
    simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hn, ← hl2,
      Option.map_some, Option.isSome_some, Option.get!_some]
    exact ⟨htd, trivial, hnr, (task_majorityViewChangeSent_nodes2 _).mp hmaj,
        hstab⟩
  dsimp only at hF
  cases hb : args.tr.base with
  | global g =>
    simp only [hb, AbstractProtocol2ViewChange.transition2,
      ProofBuilder.restrictTransition,
      AbstractProtocol2ViewChange.wrapTransition,
        AbstractProtocol2ViewChange.lockstep2] at hF
    exact hF hpre
  | local_ dest ctx l =>
    simp only [hb] at hF
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    swap
    · exfalso
      have hqn : args.qy = none := by
        have := h2.1; rw [hb] at this
        cases hq : args.qy with
        | none => rfl
        | some q => rw [hq] at this; exact absurd (this.mpr rfl) hv
      simp only [AbstractProtocol2ViewChange.transition2,
        ProofBuilder.restrictTransition, hqn,
        AbstractProtocol2ViewChange.wrapTransition, hv, ↓reduceIte] at hF
      generalize ({
          first :=
               AbstractEphemeralBroadcast.spec.ctx0,
          second := ProofBuilder.Sig.ctx0 (AbstractViewChangeVote.sig
            (Codec.Bytes M2 → AbstractViewChangeVote.PrivateCall P2) P2 M2) } :
              Context) = c0 at hF
      obtain ⟨l', e⟩ := lockstep2_local args.codec dest c0 l
      rw [e] at hF
      obtain ⟨-, rfl, -⟩ := hF hpre
      exact hv ⟨htd, hts⟩
    obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    simp only [AbstractProtocol2ViewChange.transition2,
      ProofBuilder.restrictTransition, hq,
      AbstractProtocol2ViewChange.wrapTransition, hv, and_self,
        ↓reduceIte] at hF
    generalize hC : ViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx = C at hF
    obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest C l
    rw [e2] at hF
    simp only at hF
    obtain ⟨hmsg, rfl, hvs, hsrc, hmro⟩ := hF hpre
    have hNR := reachable_node_next_local_new_view_receive args dest h1 hv h2
        (by rw [hb]; trivial)
    simp only at hNR
    rw [interpret_next_dest args dest ctx l hb hv, abstract_nextNode_dest args
      dest ctx l hb hv.1, interpretNodeHelper_nvrecv] at hNR
    have hn' : args.st.nodes[dest]!.get! = n := by rw [hn]; rfl
    have hT2 := task_transition2_local args dest ctx l hb q hq
    rw [hC] at hT2
    cases l with
    | interrupt =>
      simp only [AbstractProtocol2ViewChange.lockstep2,
        EnumeratedNetwork.Transition.local_.injEq, true_and] at e2
      subst e2; exact hmsg.elim
    | timeout t =>
      simp only [AbstractProtocol2ViewChange.lockstep2,
        EnumeratedNetwork.Transition.local_.injEq, true_and] at e2
      subst e2; exact hmsg.elim
    | message cr src msg ps =>
    simp only [AbstractProtocol2ViewChange.lockstep2] at e2
    cases hd : args.codec.dec msg with
    | none =>
      simp only [hd, EnumeratedNetwork.Transition.local_.injEq, true_and] at e2
      subst e2; exact hmsg.elim
    | some u =>
    cases u with
    | first b =>
      simp only [hd, EnumeratedNetwork.Transition.local_.injEq, true_and] at e2
      subst e2; exact hmsg.elim
    | second v =>
    simp only [hd, EnumeratedNetwork.Transition.local_.injEq, true_and] at e2
    subst e2
    have hrecv : (stepNode args dest ctx).second.recv = true := by
      simp only [stepNode]
      rw [hT2]
      simp only [AbstractProtocol2ViewChange.lockstep2, hd]
      rw [proxy2_eq_proxy args.crypto _ args.st
        ⟨.local_ dest C.second (.message cr src msg ps),
        args.tr.abs.second⟩ _, hn']
      apply (vc_nextNodeLocal_recv _ _ _ _ _).mpr
      right
      simp only [EnumeratedNetwork.transitionEvent] at hmro hvs hsrc ⊢
      rw [task_messageReceiveOk_codec _ _
        (AbstractProtocol2ViewChange.codec2 args.codec) _ _ _ _ _
        _ _ _ _ _ (by simp [AbstractProtocol2ViewChange.codec2,
                       AbstractProtocol2ViewChange.decode2,
          SumCodec2View.decode2, hd])]
      simp only [applyCodec, AbstractViewChangeVote.proxy,
        AbstractViewChangeVote.summarize, hvs, ↓reduceIte, hsrc]
      have e : (AbstractProtocol2ViewChange.state2 args.st).nodes[dest]!.get! =
          n.second := by
        simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hn,
          Option.map_some, Option.get!_some]
      rw [e] at hmro
      exact hmro
    rw [hrecv, eq_comm, av_nextNodeLocal_nvrecv, hb] at hNR
    simp only [interpretNode, hn'] at hNR
    refine ⟨rfl, ?_⟩
    rw [hn, Option.map_some, Option.get!_some]
    rcases hNR with h | h
    · exact (hnr h).elim
    · exact h

theorem task_send_fair_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (idf : NodeID)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hstab : args.st.stable = true) (hidl : idf < args.st.nodes.length)
    (hids : args.st.nodes[idf]!.isSome = true)
    (hns : args.st.nodes[idf]!.get!.second.send.isSome = false)
    (hsn : AbstractView.SomeNodeStarted
      (ProofBuilder.semiInterpretNodes interpretNode args.codec args.st))
 (hF : ProofBuilder.Fair TickOk
      (Fair args.pcall0 args.cparams args.crypto args.codec)
      (.extraF (.viewChange (.sendF idf))) args.st
      { base := ProofBuilder.restrictTransition
          ViewImplementation.context args.crypto
          args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs }) :
    ∃ m, (next args).nodes[idf]! = some m ∧ m.second.send.isSome = true := by
  have hl :=
      ProofBuilder.semiInterpretNodes_spec interpretNode args.codec args.st
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hids
  have hn' : args.st.nodes[idf]!.get! = n := by rw [hn]; rfl
  rw [hn'] at hns
  have hNI := h1.2.2.2.2.1
  have hes : AbstractViewChangeVote.ExistsStarted
      (AbstractProtocol2ViewChange.state2 args.st).nodes := by
    rw [AbstractViewChangeVote.existsStarted_iff]
    obtain ⟨sid, hsl', hss, hsv⟩ := (AbstractView.someNodeStarted_iff _).1 hsn
    rw [hl] at hsl'
    rw [semiInterpretNodes_getElem!] at hss hsv
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
        (by simpa using hss : args.st.nodes[sid]!.isSome)
    rw [hm] at hsv
    obtain ⟨-, -, -, -, hvpm, -⟩ := nodeInvar_some args.st hNI sid m hm
    refine ⟨sid, by simp only [AbstractProtocol2ViewChange.state2]; rw
                     [← hl2]; exact hsl',
      by simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hm,
                     Option.map_some,
        Option.isSome_some], ?_⟩
    simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hm,
      Option.map_some, Option.get!_some]
    simpa [interpretNodeHelper, hvpm] using hsv
  have hpre : idf < (AbstractProtocol2ViewChange.state2 args.st).nodes.length ∧
      (AbstractProtocol2ViewChange.state2 args.st).nodes[idf]!.isSome = true ∧
      (AbstractProtocol2ViewChange.state2
          args.st).nodes[idf]!.get!.send.isNone = true ∧
      AbstractViewChangeVote.ExistsStarted
        (AbstractProtocol2ViewChange.state2 args.st).nodes ∧
      (AbstractProtocol2ViewChange.state2 args.st).stable = true := by
    simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hn, ← hl2,
      Option.map_some, Option.isSome_some, Option.get!_some]
    refine ⟨hidl, trivial, by simpa using hns, hes, hstab⟩
  simp only [ProofBuilder.Fair, Fair, AbstractViewChangeVote.spec,
    AbstractViewChangeVote.Fair] at hF
  replace hF := AbstractViewChangeVote.fairHelper_sendF_apply hF
  dsimp only at hF
  cases hb : args.tr.base with
  | global g =>
    simp only [hb, AbstractProtocol2ViewChange.transition2,
      ProofBuilder.restrictTransition,
      AbstractProtocol2ViewChange.wrapTransition,
        AbstractProtocol2ViewChange.lockstep2] at hF
    exact (hF hpre).elim
  | local_ dest ctx l =>
    simp only [hb] at hF
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    swap
    · exfalso
      have hqn : args.qy = none := by
        have := h2.1; rw [hb] at this
        cases hq : args.qy with
        | none => rfl
        | some q => rw [hq] at this; exact absurd (this.mpr rfl) hv
      simp only [AbstractProtocol2ViewChange.transition2,
        ProofBuilder.restrictTransition, hqn,
        AbstractProtocol2ViewChange.wrapTransition, hv, ↓reduceIte] at hF
      generalize ({
          first :=
               AbstractEphemeralBroadcast.spec.ctx0,
          second := ProofBuilder.Sig.ctx0 (AbstractViewChangeVote.sig
            (Codec.Bytes M2 → AbstractViewChangeVote.PrivateCall P2) P2 M2) } :
              Context) = c0 at hF
      obtain ⟨l', e⟩ := lockstep2_local args.codec dest c0 l
      rw [e] at hF
      obtain ⟨rfl, -⟩ := hF hpre
      exact hv ⟨hidl, hids⟩
    obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    have hT2 := task_transition2_local args dest ctx l hb q hq
    simp only [AbstractProtocol2ViewChange.transition2,
      ProofBuilder.restrictTransition, hq,
      AbstractProtocol2ViewChange.wrapTransition, hv, and_self,
        ↓reduceIte] at hF
    generalize hC : ViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx =
        C at hF hT2
    obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest C l
    rw [e2] at hF hT2
    simp only at hF
    obtain ⟨rfl, hsend⟩ := hF hpre
    refine ⟨stepNode args dest ctx, ?_, ?_⟩
    · rw [next_nodes, nextNodes_getElem!, hb]
      simp only [hv, and_self, ↓reduceIte]
    simp only [stepNode]
    rw [hT2, proxy2_eq_proxy args.crypto _ args.st
        ⟨.local_ dest C.second l2, args.tr.abs.second⟩ _, hn']
    apply (vc_nextNodeLocal_send_isSome _ _ _ _ _).mpr
    right
    have e : (AbstractProtocol2ViewChange.state2 args.st).nodes[dest]!.get! =
        n.second := by
      simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hn,
        Option.map_some, Option.get!_some]
    rw [e] at hsend
    rcases hsend with hf | ⟨hvs, hsrc, hes'⟩
    · left; exact hf
    · right
      cases l2 with
      | interrupt => simp at hvs
      | timeout t => simp at hvs
      | message cr src msg ps =>
        have hdec : (args.codec.dec msg).isSome = true := by
          cases l with
          | interrupt => simp [AbstractProtocol2ViewChange.lockstep2] at e2
          | timeout t => simp [AbstractProtocol2ViewChange.lockstep2] at e2
          | message cr' src' msg' ps' =>
            simp only [AbstractProtocol2ViewChange.lockstep2] at e2
            cases hd : args.codec.dec msg' with
            | none => simp [hd] at e2
            | some u =>
              cases u with
              | first b => simp [hd] at e2
              | second v =>
                simp only [hd, EnumeratedNetwork.Transition.local_.injEq, true_and,
                  EnumeratedNetwork.LocalTransition.message.injEq] at e2
                obtain ⟨-, -, rfl, -⟩ := e2
                simp [hd]
        simp only [EnumeratedNetwork.transitionEvent] at hvs hsrc hes' ⊢
        have hmo := hes'
        simp only [AbstractViewChangeVote.NodeEarlySendOk] at hmo
        exact ⟨hvs, hsrc, hdec, hmo.1, hes'⟩

theorem reachable_task {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (atask : AbstractView.Task)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (next args))
    (hctx : ContextStepArgs args) :
    let _pcall := applyCodec args.pcall0 args.codec
    let apcall := interpretPrivateCall args.pcall0
    let st' := next args
    let (amu, ctask) := measure_ args.codec atask args.st
    let (amu', ctask') := measure_ args.codec atask st'

    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }

    let brtr :=
      ProofBuilder.restrictTransition ViewImplementation.context args.crypto
      args.codec args.ctx0 args.qy args.tr.base
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2) :=
      { base := brtr, abs := args.tr.abs }

    AbstractView.Fair (apcall args.codec) args.crypto args.codec atask ast atr ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.cparams args.crypto args.codec) ctask
        args.st rtr ∧
      amu = amu' ∧ ctask = ctask') := by
  cases atask with
  | commitF tdest =>
     exact reachable_task_commit args (.commitF tdest) h1 h2 h3 trivial hctx
  | terminateF tdest =>
  intro pcall apcall st'
  generalize hM : measure_ args.codec (.terminateF tdest) args.st = M
  generalize hM' : measure_ args.codec (.terminateF tdest) st' = M'
  obtain ⟨amu, ctask⟩ := M
  obtain ⟨amu', ctask'⟩ := M'
  dsimp only
  by_cases hAF : AbstractView.Fair (apcall args.codec) args.crypto args.codec
    (.terminateF tdest)
    (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st)
    { base := args.tr.base,
      abs := interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy }
  · exact Or.inl hAF
  have hAF0 := hAF
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length =
      args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  simp only [apcall, AbstractView.Fair, AbstractView.fairHelper_old,
    ProofBuilder.semiInterpretStateExtra, hl, semiInterpretNodes_getElem!,
      Option.isSome_map,
    Classical.not_imp] at hAF
  obtain ⟨⟨htd, hts, hnr, hsn, hstab⟩, -⟩ := hAF
  have hst' := task_next_stable_mono args hstab
  by_cases hmaj : MajorityViewChangeSent args.st.nodes
  · have hmaj' := (viewChange_sent_monotonic_aux args).2.2 hmaj
    simp only [measure_, hstab, hmaj, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, not_true_eq_false, Prod.mk.injEq] at hM
    simp only [st', measure_, hst', hmaj', Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, not_true_eq_false, Prod.mk.injEq] at hM'
    obtain ⟨rfl, rfl⟩ := hM
    obtain ⟨rfl, rfl⟩ := hM'
    by_cases hF : ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.cparams args.crypto args.codec)
        (.extraF (.viewChange (.receiveF tdest))) args.st
        { base := ProofBuilder.restrictTransition
            ViewImplementation.context args.crypto
            args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs }
    · exact absurd (task_receive_fair_transfer args tdest h1 h2 hmaj hF) hAF0
    · exact Or.inr (Or.inr ⟨hF, rfl, rfl⟩)
  · obtain ⟨hidl, hids, hns, hdec, hle⟩ :=
        task_send_measure args tdest hstab hmaj ⟨htd, hts⟩
    rw [hM, hM'] at hle
    rw [hM, hM'] at hdec
    simp only [measure_, hstab, hmaj, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, not_false_eq_true, Prod.mk.injEq] at hM
    obtain ⟨-, rfl⟩ := hM
    by_cases hF : ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.cparams args.crypto args.codec)
        (.extraF (.viewChange (.sendF (SeqUtil.find (Partition.compl_
          (nodesViewChangeSent args.st.nodes)
            (AbstractView.seqHonest args.st.nodes)))))) args.st
        { base := ProofBuilder.restrictTransition
            ViewImplementation.context args.crypto
            args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs }
    · exact Or.inr (Or.inl (hdec
          (task_send_fair_step args _ h1 h2 hstab hidl hids hns hsn hF)))
    · rcases hle with hlt | heq
      · exact Or.inr (Or.inl hlt)
      · simp only [Prod.mk.injEq] at heq
        exact Or.inr (Or.inr ⟨hF, heq.1, heq.2⟩)

theorem fair_eq {M1 M2 P1 P2 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (cparams : List (Option ViewImplementation.Parameters2))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (task : Task) (st : State P1 P2)
    (rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2))
    (hNI : NodesInvar st)
    (hrt : match rtr.base with
      | .local_ d c _ => d < st.nodes.length ∧ st.nodes[d]!.isSome = true →
          c.first.retire () = false
      | .global _ => True) :
    let spec1 := AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
    let spec2 := AbstractViewChangeVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let ctx0 : Context := { first := spec1.ctx0, second := spec2.ctx0 }
    AbstractProtocol2ViewChange.Fair codec ctx0
      (spec1.Fair crypto (AbstractProtocol2ViewChange.codec1 codec)
      pcall0.first)
      (spec2.Fair crypto (AbstractProtocol2ViewChange.codec2 codec)
          pcall0.second) task st rtr ↔
      Fair pcall0 cparams crypto codec task st rtr := by
  intro spec1 spec2 ctx0
  have hl1 := AbstractProtocol2ViewChange.nodes1_spec st.nodes
  cases task with
  | second vc => rfl
  | first eb =>
    simp only [AbstractProtocol2ViewChange.Fair, Fair, spec1, spec2,
               AbstractEphemeralBroadcast.spec,
      AbstractEphemeralBroadcast.Fair,
        AbstractEphemeralBroadcast.fairHelper_old,
      AbstractProtocol2ViewChange.state1, ← hl1, nodes1_getElem!,
        Option.isSome_map, ctx0]
    set c0 : Context := ⟨ProofBuilder.Sig.ctx0 (AbstractEphemeralBroadcast.sig
        (Codec.Bytes M1 → AbstractEphemeralBroadcast.PrivateCall P1) P1 M1),
      (AbstractViewChangeVote.spec (Private := P2) (Message := M2)
          (Nonce := Nonce)).ctx0⟩ with hc0
    split_ifs with hd
    · have hn : (Option.map (fun n => n.first) st.nodes[eb.dest]!).get! =
          st.nodes[eb.dest]!.get!.first := by
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd.2; rw [hn]; rfl
      have hvc : ∀ u, AbstractEphemeralBroadcast.ValidContextNodes
          (AbstractProtocol2ViewChange.nodes1 st.nodes) u ↔
            EphemeralBroadcastValidContext st.nodes u := by
        intro u
        exact ebValidContext_iff st.nodes u
      rw [hn, (commit_send_bridge_invar st hNI).2.1]
      have hvl :
          (decide ((match (AbstractProtocol2ViewChange.transition1 codec c0
          st rtr).base with
          | EnumeratedNetwork.Transition.local_ dest ctx l =>
            dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
              ¬ctx.checkTimedOut () = true ∧ ¬ctx.retire () = true ∧
                  ¬(Option.map (fun n : Node => n.first)
                      st.nodes[dest]!).get!.retired = true
          | EnumeratedNetwork.Transition.global g => True) : Prop)) =
          decide ((match rtr.base with
          | EnumeratedNetwork.Transition.local_ dest ctx l =>
            dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
              ¬ctx.first.checkTimedOut () = true
          | EnumeratedNetwork.Transition.global g => True) : Prop) := by
        apply decide_eq_decide.mpr
        obtain ⟨b, a⟩ := rtr
        cases b with
        | global g => simp [AbstractProtocol2ViewChange.transition1,
            AbstractProtocol2ViewChange.wrapTransition,
                       AbstractProtocol2ViewChange.lockstep1]
        | local_ d c l =>
          by_cases hv : d < st.nodes.length ∧ st.nodes[d]!.isSome = true
          · have hv' :
                d < (AbstractProtocol2ViewChange.nodes1 st.nodes).length ∧
                (AbstractProtocol2ViewChange.nodes1 st.nodes)[d]!.isSome =
                  true := by
              rw [← hl1, nodes1_getElem!, Option.isSome_map]; exact hv
            obtain ⟨l', e⟩ := lockstep1_local codec d c l
            have hr : c.first.retire () = false := hrt hv
            have hn' : ¬ (Option.map (fun n : Node => n.first)
                st.nodes[d]!).get!.retired = true := by
              obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
              have := (nodesInvar_cvote st hNI d hv).1
              rw [hn] at this ⊢
              exact this
            simp only [AbstractProtocol2ViewChange.transition1,
              AbstractProtocol2ViewChange.wrapTransition, hv, and_self,
                ↓reduceIte, e, hr, hn',
              Bool.false_eq_true, not_false_eq_true, and_true]
          · have hv' :
                ¬ (d < (AbstractProtocol2ViewChange.nodes1 st.nodes).length ∧
                (AbstractProtocol2ViewChange.nodes1 st.nodes)[d]!.isSome =
                  true) := by
              rw [← hl1, nodes1_getElem!, Option.isSome_map]; exact hv
            obtain ⟨l', e⟩ := lockstep1_local codec d c0 l
            simp only [AbstractProtocol2ViewChange.transition1,
              AbstractProtocol2ViewChange.wrapTransition, ↓reduceIte, e,
                hv, false_implies]
      apply Iff.of_eq
      congr 1
    · exact Iff.rfl

theorem reachable_task_top {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (atask : AbstractView.Task) :
    let _pcall := applyCodec args.pcall0 args.codec

    let apcall := interpretPrivateCall args.pcall0

    let spec1 := AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
    let spec2 := AbstractViewChangeVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let ctx0 : Context := { first := spec1.ctx0, second := spec2.ctx0 }

    let _eqvctx :=
        AbstractProtocol2ViewChange.Equivalence spec1.Eqvctx spec2.Eqvctx
    let _eqvqy :=
        AbstractProtocol2ViewChange.Equivalence spec1.Eqvqy spec2.Eqvqy

    let _init := AbstractProtocol2ViewChange.And (spec1.Init args.pcall0.first
        (JoinNetwork2.computeParams0 args.cparams))
        (spec2.Init args.pcall0.second
        (JoinNetwork2.computeParams1 args.cparams))
    let tickp := AbstractProtocol2ViewChange.And spec1.Tickp spec2.Tickp
    let qyp := AbstractProtocol2ViewChange.QueryOk
        (spec1.Qyp args.crypto (AbstractProtocol2ViewChange.codec1 args.codec)
        args.pcall0.first)
        (spec2.Qyp args.crypto (AbstractProtocol2ViewChange.codec2 args.codec)
        args.pcall0.second)

    let extra' := AbstractProtocol2ViewChange.extra args.codec ctx0
        (spec1.extra' args.crypto
            (AbstractProtocol2ViewChange.codec1 args.codec) args.pcall0.first)
          (spec2.extra' args.crypto
            (AbstractProtocol2ViewChange.codec2 args.codec) args.pcall0.second)
    let node' := AbstractProtocol2ViewChange.node args.codec ctx0
          (spec1.node' args.crypto
            (AbstractProtocol2ViewChange.codec1 args.codec) args.pcall0.first)
          (spec2.node' args.crypto
            (AbstractProtocol2ViewChange.codec2 args.codec) args.pcall0.second)
    let fair := AbstractProtocol2ViewChange.Fair args.codec ctx0
          (spec1.Fair args.crypto
            (AbstractProtocol2ViewChange.codec1 args.codec) args.pcall0.first)
          (spec2.Fair args.crypto
            (AbstractProtocol2ViewChange.codec2 args.codec) args.pcall0.second)

    args.ctx0 = ctx0
    →
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      args.crypto args.codec
      args.ctx0 ViewImplementation.context Invar Orders.Nat_
        interpretExtra interpretNode
      (interpretTransition args.pcall0 args.cparams) measure_ extra'
        node' tickp qyp fair
      (AbstractView.Fair (apcall args.codec) args.crypto args.codec)
        (AbstractView.ContextStep (apcall args.codec)) atask args.st args.tr
        args.qy := by
  intro pcall apcall spec1 spec2 ctx0 eqvctx eqvqy init tickp qyp extra'
      node' fair hctx
  simp only [ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt]
  rintro ⟨hinv, hqv, hcs⟩
  have hqv' : QueryValidity args := hqv
  have hS := (simplify_next args hqv').2
  have hR := reachable_task args atask hinv hqv'
    (reachable_invar_next args hinv hqv' hcs) hcs
  simp only [spec1, spec2, ctx0] at hctx
  simp only [extra', node', tickp, fair, spec1, spec2, ctx0, ← hctx] at hS ⊢
  rw [hS]
  have hF : ∀ task, ProofBuilder.Fair (AbstractProtocol2ViewChange.And
        (AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1)
            (Nonce := Nonce)).Tickp
        (AbstractViewChangeVote.spec (Private := P2) (Message := M2)
            (Nonce := Nonce)).Tickp)
      (AbstractProtocol2ViewChange.Fair args.codec args.ctx0
        ((AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1)
            (Nonce := Nonce)).Fair args.crypto
            (AbstractProtocol2ViewChange.codec1 args.codec) args.pcall0.first)
        ((AbstractViewChangeVote.spec (Private := P2) (Message := M2)
            (Nonce := Nonce)).Fair args.crypto
            (AbstractProtocol2ViewChange.codec2 args.codec) args.pcall0.second))
      task args.st
      { base := ProofBuilder.restrictTransition ViewImplementation.context
          args.crypto args.codec
          args.ctx0 args.qy args.tr.base, abs := args.tr.abs } ↔
      ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.cparams args.crypto args.codec) task args.st
      { base := ProofBuilder.restrictTransition ViewImplementation.context
          args.crypto args.codec
          args.ctx0 args.qy args.tr.base, abs := args.tr.abs } := by
    intro task
    cases task with
    | stabilizeF => exact Iff.rfl
    | tickF =>
      simp only [ProofBuilder.Fair, AbstractEphemeralBroadcast.spec,
                 AbstractViewChangeVote.spec,
        tickOk_and]
    | extraF t =>
      simp only [ProofBuilder.Fair]
      rw [hctx]
      refine fair_eq args.pcall0 args.cparams args.crypto args.codec t args.st _
        hinv.2.2.2.2.1 ?_
      cases hb : args.tr.base with
      | global g => simp only [ProofBuilder.restrictTransition]
      | local_ d c l =>
        simp only [ProofBuilder.restrictTransition]
        intro hv
        obtain ⟨q, hq, -, -⟩ := queryValidity_local args d c l hb hv hqv'
        simp only [hq]
        rfl
  simp only [hF, Orders.Nat_, Order.NatLess]
  exact hR

end ViewRestriction
