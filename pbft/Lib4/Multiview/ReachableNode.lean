import Lib4.Multiview.PartialInvar
import Lib4.Multiview.Reachable

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace MultiviewRestriction

theorem rn_next_local_extra {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h3 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy) :
    (next args).extra = nextExtraHelper args ctx qy args.st.nodes
      args.st.nodes[dest]!.get! := by
  unfold next
  simp only [hloc, nextExtra, hqy, h3, and_self, ↓reduceIte, false_and]

theorem rn_next_local_nodes {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h3 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy) : (next args).nodes =
      args.st.nodes.set dest
        (some (nextNode args ctx qy args.st.nodes[dest]!.get!)) := by
  unfold next
  simp only [hloc, nextNodes, hqy, h3, and_self, ↓reduceIte, false_and]

theorem rn_next_local_time {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) :
    (next args).time = args.st.time ∧ (next args).delay = args.st.delay ∧
      (next args).stable = args.st.stable := by
  unfold next
  simp only [hloc, false_and, ↓reduceIte, and_self]

theorem rn_next_local_nodes_none {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (h : args.qy = none ∨
        ¬ (dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)) :
    (next args).nodes = args.st.nodes ∧ (next args).extra = args.st.extra := by
  unfold next
  simp only [hloc, false_and, ↓reduceIte]
  rcases hq : args.qy with _ | qy
  · simp [nextNodes, nextExtra, hloc, hq]
  · rw [hq] at h
    simp only [reduceCtorEq, false_or] at h
    simp only [nextNodes, nextExtra, hloc, hq, h, ↓reduceIte, and_self]

theorem rn_next_global_time {M P Nonce : Type} (args : NextArgs M P Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hg : args.tr.base = .global g) :
    ((next args).time = args.st.time ∨
      (g = .tick ∧ TickOk args.st ∧ (next args).time = args.st.time + 1)) ∧
    (next args).delay = args.st.delay ∧
    ((next args).stable = args.st.stable ∨ (next args).stable = true) := by
  unfold next
  split_ifs with hc
  · exact ⟨Or.inl rfl, rfl, Or.inl rfl⟩
  · simp only [hg] at hc ⊢
    cases g with
    | stabilize => exact ⟨Or.inl rfl, rfl, Or.inr rfl⟩
    | tick =>
      simp only [true_and, Decidable.not_not] at hc
      exact ⟨Or.inr ⟨rfl, hc, rfl⟩, rfl, Or.inl rfl⟩
    | noop => exact ⟨Or.inl rfl, rfl, Or.inl rfl⟩

theorem rn_nextNodeLocal_time {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) : st.node.time ≤
      (AbstractView.nextNodeLocal pcall crypto codec st tr).time := by
  rcases tr with ⟨base, abs⟩
  unfold AbstractView.nextNodeLocal
  rcases base with g | ⟨d, c, l⟩
  · simp only [AbstractView.TimeoutOk, false_and, ↓reduceIte, le_refl]
  · cases l with
    | timeout t =>
      simp
        only [EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk,
        false_and, ↓reduceIte, apply_ite AbstractView.Node.time,
        ite_self]
      split_ifs <;> first | exact le_refl _ | exact Nat.le_of_lt (by assumption)
    | _ =>
      simp only [EnumeratedNetwork.transitionEvent, AbstractView.TimeoutOk,
        ↓reduceIte, apply_ite AbstractView.Node.time, ite_self, le_refl]

theorem rn_nextNodeView_time {M P Nonce : Type} (args : NextArgs M P Nonce)
    (extra : AbstractView.ExtraState P) (ctx : MultiviewAPI.Context)
    (qy : Query) (node : Node) (view : View) (h : Dafny.IMap.Mem node view) :
    (node view).get!.time ≤
      (nextNodeView args extra ctx qy node view).time := by
  unfold nextNodeView
  extract_lets vcodec stv trv vnodes
  have e : stv.node = (node view).get! := by simp [stv, proxy, h]
  split
  · have :=
      rn_nextNodeLocal_time (args.pcall0 vcodec) args.crypto vcodec stv trv
    rw [e] at this; exact this
  · rw [e]

theorem rn_nextNode_mem_of {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node) (view : View)
    (he : Dafny.IMap.Mem args.st.extra view) (hn : Dafny.IMap.Mem node view) :
    nextNode args ctx qy node view =
      some (nextNodeView args (Dafny.IMap.get args.st.extra view he) ctx qy
          node view) := by
  unfold nextNode
  have hc : Dafny.IMap.Mem args.st.extra view ∧ Dafny.IMap.Mem node view :=
      ⟨he, hn⟩
  simp only [hc, and_self, ↓reduceDIte]

theorem rn_nextNode_mem {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node) (view : View)
    (h : Dafny.IMap.Mem (nextNode args ctx qy node) view) :
    ∃ he : Dafny.IMap.Mem args.st.extra view, Dafny.IMap.Mem node view ∧
      nextNode args ctx qy node view =
        some (nextNodeView args (Dafny.IMap.get args.st.extra view he) ctx qy
            node view) := by
  by_cases hc : Dafny.IMap.Mem args.st.extra view ∧ Dafny.IMap.Mem node view
  · exact ⟨hc.1, hc.2, rn_nextNode_mem_of args ctx qy node view hc.1 hc.2⟩
  · have e : nextNode args ctx qy node view = none := by
      unfold nextNode; simp only [hc, ↓reduceDIte]
    unfold Dafny.IMap.Mem at h; rw [e] at h; simp at h

theorem rn_nextNodes_get {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h3 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy) (i : Nat) :
    (next args).nodes.length = args.st.nodes.length ∧ (next args).nodes[i]! =
      if i = dest then some (nextNode args ctx qy args.st.nodes[dest]!.get!)
      else args.st.nodes[i]! := by
  rw [rn_next_local_nodes args dest ctx l hloc h3 qy hqy]
  refine ⟨by simp, ?_⟩
  split_ifs with hi
  · subst hi; rw [getElem!_pos _ i (by simpa using h3.1), List.getElem_set_self]
  · by_cases hl : i < args.st.nodes.length
    · rw [getElem!_pos _ i (by simpa using hl), getElem!_pos _ i hl,
        List.getElem_set_ne (Ne.symm hi)]
    · rw [getElem!_neg _ i (by simpa using hl), getElem!_neg _ i hl]

def rnKctx (qy : Query) (ctx : MultiviewAPI.Context)
    (view : View) : ViewAPI.Context :=
  { pp := MultiviewImplementation.preprepareContext qy view ctx,
    checkEarlierPrepareCertificate :=
      MultiviewImplementation.checkEarlierPrepareCertificateImpl qy view }

theorem rn_baseV_message {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (ctx0 : Context) (qy : Query)
    (dest : Nat) (ctx : MultiviewAPI.Context) (created : Time) (src : NodeID)
    (msg : Runtime.Message) (presigs : List (Runtime.Message × Nonce))
    (mview : View) (vmsg : M) (hdec : codec.dec msg = some (mview, vmsg))
    (view : View) :
    baseV crypto codec (.local_ dest ctx (.message created src msg presigs))
      ctx0 (some qy) view =
      if view = mview then .local_ dest (rnKctx qy ctx view)
                            (.message created src msg presigs)
      else if view = mview + 1 then .local_ dest (rnKctx qy ctx view) .interrupt
      else .global .noop := by
  simp only [baseV, JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent,
    MultiviewImplementation.context, hdec]
  have hset : ([mview, mview+1] : List View).length =
      (JoinProgram.setOf_ [mview, mview+1]).card := by
    simp [JoinProgram.setOf_, Dafny.Seq.set_]
  by_cases h1 : mview = view
  · subst h1; simp [rnKctx]
  · simp only [h1, ↓reduceIte, hset, List.mem_cons, List.not_mem_nil, or_false]
    by_cases h2 : view = mview + 1
    · simp [h2, rnKctx]
    · simp [h2, Ne.symm h1]

theorem rn_baseV_message_none {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (ctx0 : Context) (qy : Query)
    (dest : Nat) (ctx : MultiviewAPI.Context) (created : Time) (src : NodeID)
    (msg : Runtime.Message) (presigs : List (Runtime.Message × Nonce))
    (hdec : codec.dec msg = none) (view : View) :
    baseV crypto codec (.local_ dest ctx (.message created src msg presigs))
      ctx0 (some qy) view = .global .noop := by
  simp [baseV, JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent,
    MultiviewImplementation.context, hdec]

theorem rn_baseV_interrupt {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (ctx0 : Context) (qy : Query) (dest : Nat) (ctx : MultiviewAPI.Context)
    (view : View) : baseV crypto codec
        (.local_ dest ctx (.interrupt : EnumeratedNetwork.LocalTransition Nonce)) ctx0
        (some qy) view =
      if view =
        0 then .local_ dest (rnKctx qy ctx view)
                .interrupt else .global .noop := by
  by_cases h : view = 0
  · subst h; simp [baseV, JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent,
      MultiviewImplementation.context, rnKctx, JoinProgram.setOf_,
        Dafny.Seq.set_]
  · simp [baseV, JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent,
      MultiviewImplementation.context, h, JoinProgram.setOf_, Dafny.Seq.set_]

theorem rn_baseV_timeout {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (ctx0 : Context) (qy : Query)
    (dest : Nat) (ctx : MultiviewAPI.Context) (t : Time)
    (view : View) : baseV crypto codec
        (.local_ dest ctx (.timeout t : EnumeratedNetwork.LocalTransition Nonce)) ctx0
        (some qy) view = .local_ dest (rnKctx qy ctx view) (.timeout t) := by
  simp [baseV, JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent,
    MultiviewImplementation.context, rnKctx]

theorem rn_baseV_local_ctx {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (ctx0 : Context) (qy : Query) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (view : View) (d : Nat) (vctx : ViewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce)
    (h : baseV crypto codec (.local_ dest ctx l) ctx0 (some qy) view =
        .local_ d vctx l') : d = dest ∧ vctx = rnKctx qy ctx view := by
  cases l with
  | timeout t =>
    rw [rn_baseV_timeout] at h; injection h with e1 e2; exact ⟨e1.symm, e2.symm⟩
  | interrupt =>
    rw [rn_baseV_interrupt] at h
    split_ifs at h with h0
    · injection h with e1 e2; exact ⟨e1.symm, e2.symm⟩
  | message created src msg presigs =>
    rcases hd : codec.dec msg with _ | ⟨mview, vmsg⟩
    · rw [rn_baseV_message_none crypto codec ctx0 qy dest ctx created src msg
          presigs hd] at h
      cases h
    · rw [rn_baseV_message crypto codec ctx0 qy dest ctx created src msg presigs
          mview vmsg hd] at h
      split_ifs at h with h0 h1
      · injection h with e1 e2; exact ⟨e1.symm, e2.symm⟩
      · injection h with e1 e2; exact ⟨e1.symm, e2.symm⟩

theorem rn_semi_nodes_get {Message ES1 N1 N2 : Type}
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ES1 N1 →
        NodeID → N1 → N2)
    (codec : Codec.Bytes Message) (st : ProofBuilder.AbstractState ES1 N1)
    (i : Nat) : (ProofBuilder.semiInterpretNodes refn codec st)[i]! =
      (st.nodes[i]!).map (refn codec st i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.semiInterpretNodes] using hi),
      getElem!_pos _ i hi]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.semiInterpretNodes] using hi),
      getElem!_neg _ i hi]
    rfl

theorem rn_semi_nodes_length {Message ES1 N1 N2 : Type}
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ES1 N1 →
        NodeID → N1 → N2)
    (codec : Codec.Bytes Message) (st : ProofBuilder.AbstractState ES1 N1) :
    (ProofBuilder.semiInterpretNodes refn codec st).length =
      st.nodes.length := by
  simp [ProofBuilder.semiInterpretNodes]

theorem rn_unseal_zero_some (u : MultiviewAPI.UnsealQ) (vp : ViewProof) :
    (MultiviewImplementation.unsealImplZero u vp ()).isSome = true ↔
      ((u vp ()).isSome = true ∧ (u vp ()).get!.isSome = true) := by
  unfold MultiviewImplementation.unsealImplZero
  dsimp only
  rcases u vp () with _ | _ | v <;> simp

theorem rn_interpretExtra_send {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h0 : Dafny.IMap.Mem st.extra 0) : (interpretExtra pcall0 codec st).send =
      if (Dafny.IMap.get st.extra 0 h0).send.isNone = true ∨
          (Dafny.IMap.get st.extra 0 h0).send.get!.1.isNone = true then none
      else some ((Dafny.IMap.get st.extra 0 h0).send.get!.1.get!,
        (Dafny.IMap.get st.extra 0 h0).send.get!.2) := by
  simp only [interpretExtra, interpretExtraHelper, h0, ↓reduceDIte]

theorem rn_ast_extra {ES1 ES2 N1 N2 Message : Type}
    (codec : Codec.Bytes Message)
    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ES1 N1 → ES2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ES1 N1 →
        NodeID → N1 → N2) (st : ProofBuilder.AbstractState ES1 N1) :
    (ProofBuilder.semiInterpretStateExtra codec refst refn st).extra =
      refst codec st := rfl

theorem rn_ast_nodes {ES1 ES2 N1 N2 Message : Type}
    (codec : Codec.Bytes Message)
    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ES1 N1 → ES2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ES1 N1 →
        NodeID → N1 → N2) (st : ProofBuilder.AbstractState ES1 N1) :
    (ProofBuilder.semiInterpretStateExtra codec refst refn st).nodes =
      ProofBuilder.semiInterpretNodes refn codec st := rfl

theorem rn_it_args {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h : QueryValidity args) :
    ({ crypto := args.crypto, cparams := args.cparams, codec := args.codec,
       ctx0 := ProofBuilder.treeOverNatContext0 (@AbstractView.spec P M Nonce),
       pcall0 := args.pcall0, st := args.st, tr := args.tr, qy :=
         args.qy } : NextArgs M P Nonce) =
      args := by
  obtain ⟨-, -, hc⟩ := h
  cases args; simp only at hc ⊢; rw [hc]

theorem rn_interpretExtra_priv {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) :
    (interpretExtra pcall0 codec st).priv = interpretPrivate st := by
  simp only [interpretExtra, interpretExtraHelper]
  split <;> rfl

theorem rn_check_for_viewProof_eq {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (view : View)
    (cert : ValueCertificate) : checkPrepareCertificateForViewProof pcall0 codec
      (interpretPrivate st) view cert =
      checkEarlierPrepareCertificateProxy pcall0 codec st.extra view cert := by
  simp only [checkPrepareCertificateForViewProof,
    checkPrepareCertificateForViewProofHelper,
    checkEarlierPrepareCertificateProxy,
      checkEarlierPrepareCertificateProxyPriv, interpretPrivate]
  by_cases hm : Dafny.IMap.Mem st.extra cert.view
  · have e0 : extraPrivs st.extra cert.view =
        some (Dafny.IMap.get st.extra cert.view hm).priv := by
      unfold extraPrivs; simp only [hm, ↓reduceDIte]
    have hm' := Dafny.IMap.mem_of_eq_some _ _ _ e0
    simp only [hm, hm', ↓reduceDIte, not_true_eq_false]
    rw [Dafny.IMap.get_of_eq_some _ _ _ e0 hm']
  · have e0 : extraPrivs st.extra cert.view = none := by
      unfold extraPrivs; simp only [hm, ↓reduceDIte]
    have hm' := Dafny.IMap.not_mem_of_eq_none _ _ e0
    simp only [hm, hm', ↓reduceDIte, not_false_eq_true]

theorem rn_queryValid_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option MultiviewAPI.Parameters))
    (codec : Codec.Bytes (View × M)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query)
    (h : ProofBuilder.TreeOverNatQueryValid (@AbstractView.spec P M Nonce)
        crypto codec pcall0 st id evt qy) (key : View) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      AbstractView.QueryValidHelper (pcall0 (JoinProgram.codecAt codec key))
        crypto (JoinProgram.codecAt codec key)
        ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra key hk,
          ProofBuilder.nodesOverNat st.nodes key⟩ id
            (JoinProgram.eventFor key codec.dec evt) (qy.fn key) :=
  h key

theorem rn_nextNode_at {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (h1 : Dafny.IMap.Mem args.st.extra view)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h3 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy)
    (h5 : Dafny.IMap.Mem args.st.nodes[dest]!.get! view) :
    (next args).nodes[dest]! =
      some (nextNode args ctx qy args.st.nodes[dest]!.get!) ∧
    Dafny.IMap.Mem (next args).nodes[dest]!.get! view ∧
    ((next args).nodes[dest]!.get! view).get! =
      nextNodeView args (Dafny.IMap.get args.st.extra view h1) ctx qy
        args.st.nodes[dest]!.get! view := by
  obtain ⟨-, hget⟩ := rn_nextNodes_get args dest ctx l hloc h3 qy hqy dest
  simp only [↓reduceIte] at hget
  have e := rn_nextNode_mem_of args ctx qy args.st.nodes[dest]!.get! view h1 h5
  refine ⟨hget, ?_, ?_⟩
  · rw [hget, Option.get!_some]; exact Dafny.IMap.mem_of_eq_some _ _ _ e
  · rw [hget, Option.get!_some, e, Option.get!_some]

theorem rn_query_some {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h2 : QueryValidity args) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h3 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    ∃ qy, args.qy = some qy := by
  have := h2.1.1 (by rw [hloc]; exact h3)
  exact Option.isSome_iff_exists.mp this

theorem rn_over_nat_get (nodes : List (Option Node))
    (view : View) (h : ViewsInNodes nodes view) (id : Nat)
    (hid : id < nodes.length ∧ nodes[id]!.isSome = true) :
    id < (ProofBuilder.nodesOverNat nodes view).length ∧
    (ProofBuilder.nodesOverNat nodes view)[id]! =
      some (nodes[id]!.get! view).get! := by
  refine ⟨by rw [mv_nodesOverNat_length]; exact hid.1, ?_⟩
  rw [mv_nodesOverNat_bang nodes view h id]
  rcases hn : nodes[id]! with _ | m
  · rw [hn] at hid; simp at hid
  · rfl

theorem rn_nextNodeLocal_ccert_keep {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (dest : Nat) (ctx : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l)
    (hnc : ¬ AbstractView.CommitReceiveTransitionOk codec pcall st dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) ctx.pp.unseal_) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).ccert =
      st.node.ccert := by
  rcases tr with ⟨base, abs⟩
  simp only at hb hnc
  subst hb
  cases l with
  | message created src msg presigs =>
    simp only [EnumeratedNetwork.transitionEvent] at hnc
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.TimeoutOk, hnc, apply_ite AbstractView.Node.ccert, ite_self,
      ↓reduceIte]
  | interrupt =>
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.TimeoutOk, AbstractView.CommitReceiveTransitionOk,
      false_and, ↓reduceIte]
  | timeout t =>
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.CommitReceiveTransitionOk, apply_ite AbstractView.Node.ccert,
      ite_self, false_and, ↓reduceIte]

theorem rn_nextNodeLocal_ccert_commit {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (dest : Nat) (ctx : ViewAPI.Context) (created : Time) (src : NodeID)
    (msg : Runtime.Message) (presigs : List (Runtime.Message × Nonce))
    (hb : tr.base = .local_ dest ctx (.message created src msg presigs))
    (hc : AbstractView.CommitReceiveTransitionOk codec pcall st dest
      (.message msg (EnumeratedNetwork.signMessages crypto presigs src)) ctx.pp.unseal_) :
    let ccert := pcall.commit (ViewAPI.checkViewProof ctx.pp.unseal_)
      st.extra.priv dest msg (EnumeratedNetwork.signMessages crypto presigs src)
    (AbstractView.nextNodeLocal pcall crypto codec st tr).ccert =
      some ccert.get!.2 := by
  intro ccert
  unfold AbstractView.nextNodeLocal
  simp only [hb, EnumeratedNetwork.transitionEvent]
  rw [ite_eq_left hc]

noncomputable def rnCertRead (node : Node) (b : View) : Option ViewValue :=
  let cv := pickFirstNodeCertView node 0 b
  if Dafny.IMap.Mem node cv ∧ (node cv).get!.ccert.isSome = true then
    some (node cv).get!.ccert.get!
  else none

theorem rn_interpretNode_ccert {M P : Type} (codec : Codec.Bytes (View × M))
    (st : State P) (id : NodeID) (node : Node)
    (h0 : Dafny.IMap.Mem node 0) : (interpretNode codec st id node).ccert =
      rnCertRead node (anyDormantView st.nodes) := by
  unfold interpretNode rnCertRead
  simp only [h0, ↓reduceIte]
  by_cases hc : (node 0).get!.ccert.isSome = true
  · have hp : pickFirstNodeCertView node 0 (anyDormantView st.nodes) = 0 := by
      rw [pickFirstNodeCertView]; split_ifs <;> simp_all
    simp only [hc, ↓reduceIte, Option.isSome_some, hp, h0, and_self]
  · simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]

theorem rn_pick_first_congr (node node' : Node)
    (h : ∀ v, (Dafny.IMap.Mem node v ∧ (node v).get!.ccert.isSome = true) ↔
      (Dafny.IMap.Mem node' v ∧ (node' v).get!.ccert.isSome = true))
    (v b : View) :
    pickFirstNodeCertView node v b = pickFirstNodeCertView node' v b := by
  induction v using MultiviewRestriction.pickFirstNodeCertView.induct node
      b with
  | case1 v h1 =>
    rw [MultiviewRestriction.pickFirstNodeCertView.eq_def node v b,
        MultiviewRestriction.pickFirstNodeCertView.eq_def node' v b]
    simp [h1]
  | case2 v h1 h2 =>
    rw [MultiviewRestriction.pickFirstNodeCertView.eq_def node v b,
        MultiviewRestriction.pickFirstNodeCertView.eq_def node' v b]
    simp [h1, h2, (h v).mp h2]
  | case3 v h1 h2 ih =>
    rw [MultiviewRestriction.pickFirstNodeCertView.eq_def node v b,
        MultiviewRestriction.pickFirstNodeCertView.eq_def node' v b]
    have h2' :
        ¬ (Dafny.IMap.Mem node' v ∧ (node' v).get!.ccert.isSome = true) :=
      fun h3 => h2 ((h v).mpr h3)
    simp only [h1, h2, h2', ↓reduceIte]
    exact ih

theorem rnCertRead_congr (node node' : Node) (b : View)
    (hm : ∀ v, Dafny.IMap.Mem node v ↔ Dafny.IMap.Mem node' v)
    (hc : ∀ v, Dafny.IMap.Mem node v → (node v).get!.ccert =
        (node' v).get!.ccert) : rnCertRead node b = rnCertRead node' b := by
  have h : ∀ v, (Dafny.IMap.Mem node v ∧ (node v).get!.ccert.isSome = true) ↔
      (Dafny.IMap.Mem node' v ∧ (node' v).get!.ccert.isSome = true) := by
    intro v
    constructor
    · intro ⟨a, b⟩; exact ⟨(hm v).mp a, hc v a ▸ b⟩
    · intro ⟨a, b⟩; exact ⟨(hm v).mpr a, (hc v ((hm v).mpr a)).symm ▸ b⟩
  unfold rnCertRead
  rw [rn_pick_first_congr node node' h 0 b]
  by_cases hx : Dafny.IMap.Mem node' (pickFirstNodeCertView node' 0 b) ∧
      (node' (pickFirstNodeCertView node' 0 b)).get!.ccert.isSome = true
  · have hx' := (h _).mpr hx
    simp only [hx, hx', and_self, ↓reduceIte, hc _ hx'.1]
  · have hx' : ¬ _ := fun h3 => hx ((h _).mp h3)
    simp only [hx, hx', ↓reduceIte]

theorem rnCertRead_canon (node : Node) (b : View)
    (hb : ∀ v, Dafny.IMap.Mem node v → (node v).get!.ccert.isSome =
        true → v < b) : rnCertRead node b =
      if h : ∃ v, Dafny.IMap.Mem node v ∧ (node v).get!.ccert.isSome = true then
        some (node (Nat.find h)).get!.ccert.get!
      else none := by
  have hs := pickFirstNodeCertView_spec node 0 b
  unfold rnCertRead
  generalize pickFirstNodeCertView node 0 b = r at hs ⊢
  unfold FirstNodeCertView at hs
  unfold View at *
  by_cases g1 : 0 ≥ b
  · simp only [g1, ↓reduceIte] at hs
    subst hs
    have hn : ¬ ∃ v, Dafny.IMap.Mem node v ∧
        (node v).get!.ccert.isSome = true := by
      rintro ⟨v, a, c⟩; have := hb v a c; omega
    have hn0 : ¬ (Dafny.IMap.Mem node 0 ∧ (node 0).get!.ccert.isSome = true) :=
      fun h => hn ⟨0, h⟩
    simp only [hn0, hn, ↓reduceIte, ↓reduceDIte]
  simp only [g1, ↓reduceIte] at hs
  by_cases g2 : Dafny.IMap.Mem node 0 ∧ (node 0).get!.ccert.isSome = true
  · simp only [g2] at hs
    subst hs
    have he : ∃ v, Dafny.IMap.Mem node v ∧ (node v).get!.ccert.isSome = true :=
        ⟨0, g2⟩
    have hf : Nat.find he = 0 := by simp [Nat.find_eq_zero, g2]
    simp only [g2, and_self, ↓reduceIte, he, ↓reduceDIte, hf]
  simp only [g2, ↓reduceIte] at hs
  obtain ⟨-, hrb, hnone, hlast⟩ := hs
  by_cases g3 : r < b
  · simp only [g3, ↓reduceIte] at hlast
    have he : ∃ v, Dafny.IMap.Mem node v ∧ (node v).get!.ccert.isSome = true :=
        ⟨r, hlast⟩
    have hf : Nat.find he = r := by
      rw [Nat.find_eq_iff]
      refine ⟨hlast, fun n hn ⟨a, c⟩ => ?_⟩
      have := hnone n ⟨Nat.zero_le _, hn, a⟩
      simp_all
    simp only [hlast, and_self, ↓reduceIte, he, ↓reduceDIte, hf]
  · have hrb' : r = b := by omega
    subst hrb'
    have hn : ¬ ∃ v, Dafny.IMap.Mem node v ∧
        (node v).get!.ccert.isSome = true := by
      rintro ⟨v, a, c⟩
      have := hb v a c
      have := hnone v ⟨Nat.zero_le _, this, a⟩
      simp_all
    have hn0 : ¬ (Dafny.IMap.Mem node r ∧ (node r).get!.ccert.isSome = true) :=
      fun h => hn ⟨r, h⟩
    simp only [hn0, hn, ↓reduceIte, ↓reduceDIte]

theorem rnCertRead_bound (node : Node) (b1 b2 : View)
    (hb : ∀ v, Dafny.IMap.Mem node v → (node v).get!.ccert.isSome = true →
        v < b1 ∧ v < b2) : rnCertRead node b1 = rnCertRead node b2 := by
  rw [rnCertRead_canon node b1 (fun v a c => (hb v a c).1),
    rnCertRead_canon node b2 (fun v a c => (hb v a c).2)]

theorem rn_nextNodeView_ccert_keep {M P Nonce : Type}
    (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node)
    (extra : AbstractView.ExtraState P)
    (view : View) (hm : Dafny.IMap.Mem node view)
    (hnc : (node view).get!.ccert.isSome = true ∨
      ∀ d c cr s m p, (transitionV args.crypto args.codec args.tr args.ctx0
        args.qy view).base ≠ .local_ d c (.message cr s m p)) :
    (nextNodeView args extra ctx qy node view).ccert =
      (node view).get!.ccert := by
  have hsn : (if Dafny.IMap.Mem node
      view then (node view).get! else AbstractView.initNode) =
      (node view).get! := by simp [hm]
  unfold nextNodeView
  extract_lets vcodec stv trv vnodes
  have e : stv.node = (node view).get! := by simp [stv, proxy, hm]
  rcases hb : trv.base with g | ⟨d, vctx, l'⟩
  · simp only; rw [e]
  · simp only
    rw [← e]
    apply rn_nextNodeLocal_ccert_keep _ _ _ _ _ d vctx l' hb
    · intro hcr
      rcases hnc with hnc | hnc
      · unfold AbstractView.CommitReceiveTransitionOk at hcr
        split at hcr
        · obtain ⟨-, -, -, -, -, h6, -⟩ := hcr
          rw [e] at h6
          simp_all
        · exact hcr
      · cases l' with
        | message cr s m p => exact hnc d vctx cr s m p hb
        | _ =>
           simp
            [AbstractView.CommitReceiveTransitionOk, EnumeratedNetwork.transitionEvent]
            at hcr

set_option linter.unusedTactic false in
theorem rn_abs_nextNodeLocal_ccert {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l)
    (hnc : ¬ AbstractMultiview.CommitReceiveTransitionOk codec pcall st dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) ctx.unseal_ ∨
      st.node.ccert.isSome = true) :
    (AbstractMultiview.nextNodeLocal pcall crypto codec st tr).ccert =
      st.node.ccert := by
  unfold AbstractMultiview.nextNodeLocal
  simp only [hb]
  have hnc' : ¬ (AbstractMultiview.CommitReceiveTransitionOk codec pcall st dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) ctx.unseal_ ∧
      st.node.ccert.isNone = true) := by
    rintro ⟨a, b⟩
    rcases hnc with c | c
    · exact c a
    · simp_all
  rw [ite_eq_right hnc']
  cases l <;> split <;> rfl

theorem rn_nextExtra_at {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (h1 : Dafny.IMap.Mem args.st.extra view)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h3 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy) :
    ∃ h' : Dafny.IMap.Mem (next args).extra view,
      Dafny.IMap.get (next args).extra view h' =
        nextExtraView args ctx qy args.st.nodes args.st.nodes[dest]!.get!
          (Dafny.IMap.get args.st.extra view h1) view := by
  have he := rn_next_local_extra args dest ctx l hloc h3 qy hqy
  have e :
      (next args).extra view = some (nextExtraView args ctx qy args.st.nodes
      args.st.nodes[dest]!.get! (Dafny.IMap.get args.st.extra view h1)
        view) := by
    rw [he]; unfold nextExtraHelper; simp only [h1, ↓reduceDIte]
  exact ⟨Dafny.IMap.mem_of_eq_some _ _ _ e, Dafny.IMap.get_of_eq_some _ _ _ e _⟩

theorem rn_transitionV_base {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) :
    (transitionV args.crypto args.codec args.tr args.ctx0 args.qy view).base =
      baseV args.crypto args.codec args.tr.base args.ctx0 args.qy view := rfl

theorem rn_transitionV_not_message {M P Nonce : Type}
    (args : NextArgs M P Nonce) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (qy : Query)
    (hqy : args.qy = some qy)
    (hl : match l with
      | .message _ _ msg _ => (args.codec.dec msg).isNone = true
      | _ => True)
    (view : View) :
    ∀ d c cr s m p,
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy view).base ≠
      .local_ d c (.message cr s m p) := by
  intro d c cr s m p
  rw [rn_transitionV_base, hloc, hqy]
  cases l with
  | message created src msg presigs =>
    simp only [Option.isNone_iff_eq_none] at hl
    rw [rn_baseV_message_none args.crypto args.codec args.ctx0 qy dest ctx
        created src msg presigs hl]
    simp
  | interrupt => rw [rn_baseV_interrupt]; split_ifs <;> simp
  | timeout t => rw [rn_baseV_timeout]; simp

def RnAGate {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) : Prop :=
  let ast := ProofBuilder.semiInterpretStateExtra args.codec
    (interpretExtra args.pcall0) interpretNode args.st
  AbstractMultiview.ValidContextNodes ast.nodes ctx.unseal_ ∧
  AbstractMultiview.ValidContextExtra ast.extra ctx.unseal_

theorem rn_gate_invar {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hp : PartialInvar args.pcall0 args.codec args.st) (hg : RnAGate args ctx) :
    PartialInvarViews args.pcall0 args.codec (next args) := by
  have hz := viewZeroContextOk_from_abstract args h1 dest ctx l hloc hg
  have hn' := simplify_next' args h1.1 h2
  rw [hn'] at h3 ⊢
  exact partialInvar_next_views args h1 hp.1 h2 h3 hz

theorem rn_absNode_ccert {M P Nonce : Type}
    (args : NextArgs M P Nonce) (id : NodeID)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (anode : AbstractMultiview.Node) (hnc : id ≠ dest ∨
      ¬ AbstractMultiview.CommitReceiveTransitionOk args.codec
        (interpretPrivateCall args.pcall0 args.codec)
        (AbstractMultiview.proxy ctx.unseal_
          (interpretPrivateCall args.pcall0 args.codec)
          args.crypto (ProofBuilder.semiInterpretStateExtra args.codec
            (interpretExtra args.pcall0) interpretNode args.st) anode) dest
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) ctx.unseal_ ∨
      anode.ccert.isSome = true) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    (AbstractMultiview.nextNode ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec ast atr id anode).ccert = anode.ccert := by
  intro ast atr
  unfold AbstractMultiview.nextNode
  simp only [atr, hloc]
  split_ifs with hid
  · subst hid
    have hnc' : ¬ AbstractMultiview.CommitReceiveTransitionOk args.codec
        (interpretPrivateCall args.pcall0 args.codec)
        (AbstractMultiview.proxy ctx.unseal_
          (interpretPrivateCall args.pcall0 args.codec)
          args.crypto ast anode) id
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l)) ctx.unseal_ ∨
        (AbstractMultiview.proxy ctx.unseal_
          (interpretPrivateCall args.pcall0 args.codec)
          args.crypto ast anode).node.ccert.isSome = true := by
      rcases hnc with h | h
      · exact absurd rfl h
      · exact h
    exact rn_abs_nextNodeLocal_ccert _ _ _ _ _ id ctx l rfl hnc'
  · rfl

theorem rn_started_below_bound (nodes : List (Option Node))
    (h : ExistsDormantView nodes)
    (id : Nat) (hid : id < nodes.length ∧ nodes[id]!.isSome = true)
    (v : View) (hm : Dafny.IMap.Mem nodes[id]!.get! v)
    (hvp : (nodes[id]!.get! v).get!.vproof.isSome = true) :
    v < anyDormantView nodes := by
  by_contra hc
  have hd : DormantView nodes (anyDormantView nodes) := by
    unfold anyDormantView; simp only [h, ↓reduceDIte]; exact
        Classical.choose_spec h
  have := hd v (by unfold View at *; omega) id ⟨hid.1, hid.2, hm⟩
  simp_all

theorem rn_nextNodeView_commit {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node)
    (extra : AbstractView.ExtraState P)
    (view : View) (dest : Nat) (created : Time)
    (src : NodeID) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce)) (hb :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy view).base =
      .local_ dest (rnKctx qy ctx view) (.message created src msg presigs))
    (hc : AbstractView.CommitReceiveTransitionOk
      (JoinProgram.codecAt args.codec view)
      (args.pcall0 (JoinProgram.codecAt args.codec view))
      (proxy (args.pcall0 (JoinProgram.codecAt args.codec view)) args.st extra
        args.st.nodes node
        view) dest (.message msg (EnumeratedNetwork.signMessages args.crypto presigs src))
      (MultiviewImplementation.unsealImpl qy view ctx.unseal_)) :
    let c := (args.pcall0 (JoinProgram.codecAt args.codec view)).commit
      (ViewAPI.checkViewProof
          (MultiviewImplementation.unsealImpl qy view ctx.unseal_)) extra.priv
      dest msg (EnumeratedNetwork.signMessages args.crypto presigs src)
    (nextNodeView args extra ctx qy node view).ccert =
      some c.get!.2 := by
  intro c
  unfold nextNodeView
  extract_lets vcodec stv trv vnodes
  have hb' : trv.base = _ := hb
  simp only [hb']
  exact rn_nextNodeLocal_ccert_commit _ _ _ _ _ dest (rnKctx qy ctx view)
      created src msg presigs hb' hc

theorem rn_nextNodeView_no_commit {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node)
    (extra : AbstractView.ExtraState P)
    (view : View) (dest : Nat) (created : Time)
    (src : NodeID) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce)) (hb :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy view).base =
      .local_ dest (rnKctx qy ctx view) (.message created src msg presigs))
    (hm : Dafny.IMap.Mem node view)
    (hc : ¬ AbstractView.CommitReceiveTransitionOk
      (JoinProgram.codecAt args.codec view)
      (args.pcall0 (JoinProgram.codecAt args.codec view))
      (proxy (args.pcall0 (JoinProgram.codecAt args.codec view)) args.st extra
        args.st.nodes node
        view) dest (.message msg (EnumeratedNetwork.signMessages args.crypto presigs src))
      (MultiviewImplementation.unsealImpl qy view ctx.unseal_)) :
    (nextNodeView args extra ctx qy node view).ccert =
      (node view).get!.ccert := by
  unfold nextNodeView
  extract_lets vcodec stv trv vnodes
  have e : stv.node = (node view).get! := by simp [stv, proxy, hm]
  have hb' : trv.base = _ := hb
  simp only [hb']
  rw [← e]
  exact rn_nextNodeLocal_ccert_keep _ _ _ _ _ dest (rnKctx qy ctx view) _ hb' hc

theorem rn_absNode_ccert_commit {M P Nonce : Type}
    (args : NextArgs M P Nonce) (dest : Nat) (ctx : MultiviewAPI.Context)
    (created : Time) (src : NodeID) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce))
    (hloc : args.tr.base = .local_ dest ctx (.message created src msg presigs))
    (anode : AbstractMultiview.Node)
    (hc : AbstractMultiview.CommitReceiveTransitionOk args.codec
        (interpretPrivateCall args.pcall0 args.codec)
        (AbstractMultiview.proxy ctx.unseal_
          (interpretPrivateCall args.pcall0 args.codec)
          args.crypto (ProofBuilder.semiInterpretStateExtra args.codec
            (interpretExtra args.pcall0) interpretNode args.st) anode) dest
        (.message msg (EnumeratedNetwork.signMessages args.crypto presigs src))
          ctx.unseal_) (hn : anode.ccert.isNone = true) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    (AbstractMultiview.nextNode ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec ast atr dest anode).ccert =
      some ((interpretPrivateCall args.pcall0 args.codec).commit ctx.unseal_
        ast.extra.priv dest
        msg (EnumeratedNetwork.signMessages args.crypto presigs src)).get! := by
  intro ast atr
  unfold AbstractMultiview.nextNode
  simp only [atr, hloc, ↓reduceIte]
  unfold AbstractMultiview.nextNodeLocal
  simp only [EnumeratedNetwork.transitionEvent]
  rw [ite_eq_left ⟨hc, by simpa [AbstractMultiview.proxy_old] using hn⟩]
  rfl

theorem rnCertRead_some (node : Node) (b : View)
    (hb : ∀ v, Dafny.IMap.Mem node v →
        (node v).get!.ccert.isSome = true → v < b)
    (hmatch : ∀ v w, Dafny.IMap.Mem node v → Dafny.IMap.Mem node w →
      (node v).get!.ccert.isSome = true → (node w).get!.ccert.isSome = true →
      (node v).get!.ccert.get! = (node w).get!.ccert.get!)
    (v : View) (hm : Dafny.IMap.Mem node v)
    (hc : (node v).get!.ccert.isSome = true) :
    rnCertRead node b = some (node v).get!.ccert.get! := by
  rw [rnCertRead_canon node b hb]
  have he : ∃ v, Dafny.IMap.Mem node v ∧ (node v).get!.ccert.isSome = true :=
      ⟨v, hm, hc⟩
  simp only [he, ↓reduceDIte]
  have hs := Nat.find_spec he
  rw [hmatch _ v hs.1 hm hs.2 hc]

theorem rnCertRead_none (node : Node) (b : View)
    (hn : ∀ v, Dafny.IMap.Mem node v → (node v).get!.ccert.isSome = false) :
    rnCertRead node b = none := by
  unfold rnCertRead
  have : ¬ (Dafny.IMap.Mem node (pickFirstNodeCertView node 0 b) ∧
      (node (pickFirstNodeCertView node 0 b)).get!.ccert.isSome = true) := by
    rintro ⟨a, c⟩; rw [hn _ a] at c; exact absurd c (by decide)
  simp only [this, ↓reduceIte]

theorem rn_nvp_timeout {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (dest : Nat) (ctx : ViewAPI.Context) (t : Time)
    (hb : tr.base = .local_ dest ctx (.timeout t)) :
    AbstractView.nextNodeViewProof pcall crypto codec st tr =
      st.node.vproof := by
  unfold AbstractView.nextNodeViewProof
  simp only [hb]
  split_ifs <;> rfl

theorem rn_nextNodeLocal_timeout_fields {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (dest : Nat) (ctx : ViewAPI.Context) (t : Time)
    (hb : tr.base = .local_ dest ctx (.timeout t)) :
    let r := AbstractView.nextNodeLocal pcall crypto codec st tr
    r.vproof = st.node.vproof ∧ r.start = st.node.start ∧
    r.time = (if st.node.time < t ∧ t ≤ st.time then t else st.node.time) := by
  intro r
  have hvp := rn_nvp_timeout pcall crypto codec st tr dest ctx t hb
  have hto : AbstractView.TimeoutOk st.node st.time tr ↔ st.node.time < t ∧
      t ≤ st.time := by unfold AbstractView.TimeoutOk; rw [hb]
  simp only [r]
  unfold AbstractView.nextNodeLocal
  simp
    only [hb, EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk,
    ↓reduceIte, false_and]
  rw [hvp]
  by_cases h : AbstractView.TimeoutOk st.node st.time tr
  · rw [ite_eq_left h]
    have h' := hto.mp h
    simp only [h', and_self, ↓reduceIte]
    split_ifs <;> simp
  · rw [ite_eq_right h]
    have h' : ¬ (st.node.time < t ∧ t ≤ st.time) := fun x => h (hto.mpr x)
    simp only [h', ↓reduceIte]
    simp

theorem rn_nextNodeLocal_fields {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (dest : Nat) (ctx : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) (hl : ∀ t, l ≠ .timeout t) :
    let r := AbstractView.nextNodeLocal pcall crypto codec st tr
    let vp := AbstractView.nextNodeViewProof pcall crypto codec st tr
    r.vproof = vp ∧
    r.start = (if st.node.vproof.isNone = true ∧ vp.isSome = true then st.node.time
      else st.node.start) ∧
    r.time = st.node.time := by
  intro r vp
  rcases tr with ⟨base, abs⟩
  simp only at hb
  subst hb
  have hto : ¬ AbstractView.TimeoutOk st.node st.time
      ⟨.local_ dest ctx l, abs⟩ := by
    unfold AbstractView.TimeoutOk
    cases l with
    | timeout t => exact absurd rfl (hl t)
    | _ => simp
  simp only [r]
  cases l with
  | timeout t => exact absurd rfl (hl t)
  | interrupt =>
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.CommitReceiveTransitionOk, ↓reduceIte, false_and]
    rw [ite_eq_right hto]
    exact ⟨rfl, rfl, rfl⟩
  | message created src msg presigs =>
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent, hto,
      ↓reduceIte, apply_ite AbstractView.Node.vproof,
      apply_ite AbstractView.Node.start, apply_ite AbstractView.Node.time,
      ite_self]
    and_intros <;> first | rfl | trivial

theorem rn_abs_nvp_timeout {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context) (t : Time)
    (hb : tr.base = .local_ dest ctx (.timeout t)) :
    AbstractMultiview.nextNodeViewProof pcall crypto codec st tr =
      st.node.vproof := by
  unfold AbstractMultiview.nextNodeViewProof
  simp only [hb]
  split_ifs <;> rfl

theorem rn_abs_nextNodeLocal_timeout_fields {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context) (t : Time)
    (hb : tr.base = .local_ dest ctx (.timeout t)) :
    let r := AbstractMultiview.nextNodeLocal pcall crypto codec st tr
    r.vproof = st.node.vproof ∧ r.start = st.node.start ∧
    r.time = (if st.node.time < t ∧ t ≤ st.time then t else st.node.time) := by
  intro r
  have hvp := rn_abs_nvp_timeout pcall crypto codec st tr dest ctx t hb
  have hto : AbstractMultiview.TimeoutOk st.node st.time tr ↔ st.node.time < t ∧
      t ≤ st.time := by unfold AbstractMultiview.TimeoutOk; rw [hb]
  simp only [r]
  unfold AbstractMultiview.nextNodeLocal
  simp only [hb, EnumeratedNetwork.transitionEvent,
    AbstractMultiview.CommitReceiveTransitionOk, ↓reduceIte, false_and]
  rw [hvp]
  by_cases h : AbstractMultiview.TimeoutOk st.node st.time tr
  · rw [ite_eq_left h]
    have h' := hto.mp h
    simp only [h', and_self, ↓reduceIte]
  · rw [ite_eq_right h]
    have h' : ¬ (st.node.time < t ∧ t ≤ st.time) := fun x => h (hto.mpr x)
    simp only [h', ↓reduceIte]
    simp

theorem rn_abs_nextNodeLocal_fields {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) (hl : ∀ t, l ≠ .timeout t) :
    let r := AbstractMultiview.nextNodeLocal pcall crypto codec st tr
    let vp := AbstractMultiview.nextNodeViewProof pcall crypto codec st tr
    r.vproof = vp ∧
    r.start = (if st.node.vproof.isNone = true ∧ vp.isSome = true then st.node.time
      else st.node.start) ∧
    r.time = st.node.time := by
  intro r vp
  have hto : ¬ AbstractMultiview.TimeoutOk st.node st.time tr := by
    unfold AbstractMultiview.TimeoutOk; rw [hb]
    cases l with
    | timeout t => exact absurd rfl (hl t)
    | _ => simp
  simp only [r]
  unfold AbstractMultiview.nextNodeLocal
  simp only [hb]
  cases l with
  | timeout t => exact absurd rfl (hl t)
  | interrupt =>
    simp only [EnumeratedNetwork.transitionEvent,
      AbstractMultiview.CommitReceiveTransitionOk, ↓reduceIte, false_and]
    rw [ite_eq_right hto]
    exact ⟨rfl, rfl, rfl⟩
  | message created src msg presigs =>
    simp only [EnumeratedNetwork.transitionEvent]
    rw [ite_eq_right hto]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp only [apply_ite AbstractMultiview.Node.vproof,
      apply_ite AbstractMultiview.Node.start,
      apply_ite AbstractMultiview.Node.time, ite_self] <;>
    rfl

theorem rn_interpretNode_fields {M P : Type} (codec : Codec.Bytes (View × M))
    (st : State P) (id : NodeID) (node : Node) (h0 : Dafny.IMap.Mem node 0) :
    (interpretNode codec st id node).start = (node 0).get!.start ∧
    (interpretNode codec st id node).time = (node 0).get!.time ∧
    (interpretNode codec st id node).vproof =
      (node 0).get!.vproof.map (·.1) := by
  unfold interpretNode
  simp only [h0, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [apply_ite AbstractMultiview.Node.start,
      apply_ite AbstractMultiview.Node.time,
      apply_ite AbstractMultiview.Node.vproof, ite_self]
  rcases (node 0).get!.vproof with _ | v <;> rfl

theorem rn_it_vproof {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h : QueryValidity args) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hdv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy) (h0 : Dafny.IMap.Mem args.st.extra 0)
    (hn0 : Dafny.IMap.Mem args.st.nodes[dest]!.get! 0) :
    (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy).vproof =
      match (transitionV args.crypto args.codec args.tr args.ctx0
          args.qy 0).base with
      | .local_ .. =>
        (nextNodeView args (Dafny.IMap.get args.st.extra 0 h0) ctx qy
          args.st.nodes[dest]!.get! 0).vproof.map (·.1)
      | .global _ => none := by
  unfold interpretTransition interpretTransitionHelper
  simp only [rn_it_args args h]
  have h0' : ¬ ¬ Dafny.IMap.Mem args.st.extra 0 := not_not.mpr h0
  simp only [h0', ↓reduceDIte]
  have hc : ProofBuilder.treeOverNatContext0 (@AbstractView.spec P M Nonce) =
      args.ctx0 := h.2.2.symm
  simp only [hc]
  rcases hb :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy 0).base with
    g | ⟨d, c, l'⟩
  · simp only
  · simp only
    have hd : d = dest :=
      (rn_baseV_local_ctx args.crypto args.codec args.ctx0 qy
      dest ctx l 0 d c l'
      (by rw [rn_transitionV_base, hloc, hqy] at hb; exact hb)).1
    subst hd
    simp only [hloc, hqy, hdv, hn0, and_self, ↓reduceIte]
    rcases (nextNodeView args (Dafny.IMap.get args.st.extra 0 h0) ctx qy
      args.st.nodes[d]!.get! 0).vproof with _ | v <;> rfl

theorem rn_nvp_zero_unseal_ok {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) (qy : Query)
    (ctx : MultiviewAPI.Context) (dest : Nat) (created : Time) (src : NodeID)
    (msg : Runtime.Message) (presigs : List (Runtime.Message × Nonce))
    (hb : tr.base = .local_ dest (rnKctx qy ctx 0)
        (.message created src msg presigs)) (hn : st.node.vproof.isNone = true)
    (hs : (AbstractView.nextNodeViewProof pcall crypto codec st tr).isSome =
        true) :
    let vp := (AbstractView.nextNodeViewProof pcall crypto codec st tr).get!.1
    (ctx.unseal_ vp ()).isSome = true ∧
      (ctx.unseal_ vp ()).get!.isSome = true := by
  intro vp
  have hu : (rnKctx qy ctx 0).pp.unseal_ =
      MultiviewImplementation.unsealImplZero ctx.unseal_ := by
    simp [rnKctx, MultiviewImplementation.preprepareContext,
        MultiviewImplementation.unsealImpl]
  have hn' : ¬ st.node.vproof.isSome = true := by simpa using hn
  simp only [vp]
  unfold AbstractView.nextNodeViewProof at hs ⊢
  simp only [hb, hn', ↓reduceIte, EnumeratedNetwork.transitionEvent,
    AbstractView.InterruptWakeTransitionOk, hu] at hs ⊢
  by_cases hc : AbstractView.CheckViewProof pcall
      (MultiviewImplementation.unsealImplZero ctx.unseal_)
      st.extra.priv st.node dest
        (.message msg (EnumeratedNetwork.signMessages crypto presigs src))
  · rw [ite_eq_left hc]
    unfold AbstractView.CheckViewProof at hc
    obtain ⟨-, h2⟩ := hc hn
    exact (rn_unseal_zero_some ctx.unseal_ _).mp h2
  · rw [ite_eq_right hc] at hs ⊢
    simp only [true_and] at hs ⊢
    by_cases ha : (tr.abs.vproof.isSome = true ∧
        (MultiviewImplementation.unsealImplZero ctx.unseal_ tr.abs.vproof.get!
            ()).isSome = true)
    · simp only [ha, and_self, ↓reduceIte]
      exact (rn_unseal_zero_some ctx.unseal_ _).mp ha.2
    · simp only [ha, ↓reduceIte] at hs
      simp at hn; rw [hn] at hs; simp at hs

theorem rn_nextNodeView_local {M P Nonce : Type} (args : NextArgs M P Nonce)
    (extra : AbstractView.ExtraState P) (ctx : MultiviewAPI.Context)
    (qy : Query) (node : Node) (view : View) (d : Nat) (c : ViewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce)
    (hb : (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
        view).base = .local_ d c l') :
    nextNodeView args extra ctx qy node view = AbstractView.nextNodeLocal
        (args.pcall0 (JoinProgram.codecAt args.codec view)) args.crypto
        (JoinProgram.codecAt args.codec view)
        (proxy (args.pcall0 (JoinProgram.codecAt args.codec view)) args.st extra
          args.st.nodes node view)
        (transitionV args.crypto args.codec args.tr args.ctx0
            args.qy view) := by
  unfold nextNodeView
  simp only [hb]

theorem rn_nextNodeView_global {M P Nonce : Type} (args : NextArgs M P Nonce)
    (extra : AbstractView.ExtraState P) (ctx : MultiviewAPI.Context)
    (qy : Query) (node : Node) (view : View) (g : EnumeratedNetwork.GlobalTransition)
    (hb : (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
        view).base = .global g) (hm : Dafny.IMap.Mem node view) :
    nextNodeView args extra ctx qy node view = (node view).get! := by
  unfold nextNodeView
  simp only [hb, proxy, hm, ↓reduceIte]

theorem rn_proxy_node {P : Type} (pcall : AbstractView.PrivateCall P)
    (st : State P) (extra : AbstractView.ExtraState P)
    (nodes : List (Option Node)) (node : Node)
    (view : View) (hm : Dafny.IMap.Mem node view) :
    (proxy pcall st extra nodes node view).node = (node view).get! := by
  simp [proxy, hm]

theorem rn_destNode_fields {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hdv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := .local_ dest ctx l,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let anode := interpretNode args.codec args.st dest args.st.nodes[dest]!.get!
    let n' :=
      interpretNode args.codec (next args) dest (next args).nodes[dest]!.get!
    let r := AbstractMultiview.nextNodeLocal
      (interpretPrivateCall args.pcall0 args.codec)
      args.crypto args.codec (AbstractMultiview.proxy ctx.unseal_
        (interpretPrivateCall args.pcall0 args.codec) args.crypto ast anode) atr
    n'.start = r.start ∧ n'.time = r.time ∧ n'.vproof = r.vproof := by
  intro ast atr anode n' r
  obtain ⟨qy, hqy⟩ := rn_query_some args h2 dest ctx l hloc hdv
  have h0 : Dafny.IMap.Mem args.st.extra 0 := (h1.1 0).1
  have hn0 : Dafny.IMap.Mem args.st.nodes[dest]!.get! 0 := (h1.1 0).2.1 dest hdv
  obtain ⟨hget, hn0', hnv⟩ :=
      rn_nextNode_at args 0 h0 dest ctx l hloc hdv qy hqy hn0
  obtain ⟨a1, a2, a3⟩ :=
      rn_interpretNode_fields args.codec (next args) dest _ hn0'
  obtain ⟨b1, b2, b3⟩ := rn_interpretNode_fields args.codec args.st dest _ hn0
  simp only [n']
  rw [a1, a2, a3, hnv]
  have hasp : (AbstractMultiview.proxy ctx.unseal_
      (interpretPrivateCall args.pcall0 args.codec)
      args.crypto ast anode).node = anode := rfl
  have htime : (AbstractMultiview.proxy ctx.unseal_
      (interpretPrivateCall args.pcall0 args.codec)
      args.crypto ast anode).time = args.st.time := rfl
  have hsize : (AbstractMultiview.proxy ctx.unseal_
      (interpretPrivateCall args.pcall0 args.codec)
      args.crypto ast anode).size = args.st.nodes.length := by
    simp [AbstractMultiview.proxy_old, ast, rn_ast_nodes, rn_semi_nodes_length]
  have hb0 :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy 0).base =
      baseV args.crypto args.codec (.local_ dest ctx l) args.ctx0
        (some qy) 0 := by
    rw [rn_transitionV_base, hloc, hqy]
  cases l with
  | timeout t =>
    rw [rn_baseV_timeout] at hb0
    rw [rn_nextNodeView_local args _ ctx qy _ 0 _ _ _ hb0]
    obtain ⟨c1, c2, c3⟩ :=
        rn_nextNodeLocal_timeout_fields _ _ _ _ _ dest _ t hb0
    obtain ⟨d1, d2, d3⟩ :=
        rn_abs_nextNodeLocal_timeout_fields _ _ _ _ atr dest ctx t rfl
    simp only [r]
    rw [c1, c2, c3, d1, d2, d3, hasp, htime, rn_proxy_node _ _ _ _ _ _
        hn0, b1, b2, b3]
    exact ⟨rfl, rfl, rfl⟩
  | interrupt =>
    rw [rn_baseV_interrupt, ite_eq_left rfl] at hb0
    rw [rn_nextNodeView_local args _ ctx qy _ 0 _ _ _ hb0]
    have hnt : ∀ t,
        (EnumeratedNetwork.LocalTransition.interrupt : EnumeratedNetwork.LocalTransition Nonce) ≠
        .timeout t := fun t h => by cases h
    obtain ⟨c1, c2, c3⟩ := rn_nextNodeLocal_fields _ _ _ _ _ dest _ _ hb0 hnt
    obtain ⟨d1, d2, d3⟩ :=
        rn_abs_nextNodeLocal_fields _ _ _ _ atr dest ctx _ rfl hnt
    have hitv := rn_it_vproof args h2 dest ctx _ hloc hdv qy hqy h0 hn0
    rw [hb0] at hitv
    simp only at hitv
    rw [rn_nextNodeView_local args _ ctx qy _ 0 _ _ _ hb0, c1] at hitv
    simp only [r]
    rw [c1, c2, c3, d1, d2, d3, hasp, rn_proxy_node _ _ _ _ _ _ hn0, b1, b2, b3]
    have hvp : AbstractMultiview.nextNodeViewProof
        (interpretPrivateCall args.pcall0 args.codec)
        args.crypto args.codec (AbstractMultiview.proxy ctx.unseal_
          (interpretPrivateCall args.pcall0 args.codec) args.crypto
            ast anode) atr =
        (AbstractView.nextNodeViewProof
          (args.pcall0 (JoinProgram.codecAt args.codec 0))
          args.crypto (JoinProgram.codecAt args.codec 0)
          (proxy (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
            (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
              args.st.nodes[dest]!.get! 0)
          (transitionV args.crypto args.codec args.tr args.ctx0 args.qy 0)).map
            (·.1) := by
      have hpn : (proxy (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
          (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
            args.st.nodes[dest]!.get! 0).node =
          (args.st.nodes[dest]!.get! 0).get! := rn_proxy_node _ _ _ _ _ _ hn0
      have hps : (proxy (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
          (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
            args.st.nodes[dest]!.get! 0).size =
          args.st.nodes.length := rfl
      have hav : anode.vproof =
          ((args.st.nodes[dest]!.get! 0).get!.vproof).map (·.1) := b3
      unfold AbstractMultiview.nextNodeViewProof
      simp only [hasp, hav, Option.isSome_map, atr, hitv]
      by_cases hn : (args.st.nodes[dest]!.get! 0).get!.vproof.isSome = true
      · simp only [hn, ↓reduceIte]
        unfold AbstractView.nextNodeViewProof
        simp only [hpn, hn, ↓reduceIte]
      · simp only [hn, ↓reduceIte, Bool.false_eq_true]
        have hnn : (args.st.nodes[dest]!.get! 0).get!.vproof =
            none := by simpa using hn
        have hX : AbstractView.nextNodeViewProof
            (args.pcall0 (JoinProgram.codecAt args.codec 0))
            args.crypto (JoinProgram.codecAt args.codec 0)
            (proxy (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
              (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
                args.st.nodes[dest]!.get! 0)
            (transitionV args.crypto args.codec args.tr args.ctx0 args.qy 0) =
            match ctx.interrupt () with
            | .send val pay =>
               if val.isSome = true then some (pay, val, none) else none
            | .noop => none := by
          unfold AbstractView.nextNodeViewProof
          unfold AbstractView.InterruptWakeTransitionOk
              AbstractView.CheckViewProof
          simp only [hpn, hnn, hb0, Option.isSome_none, Bool.false_eq_true,
            ↓reduceIte, hps,
            EnumeratedNetwork.transitionEvent, Option.isNone_none, false_and, true_and]
          simp only [rnKctx, MultiviewImplementation.preprepareContext,
            MultiviewImplementation.interruptImpl]
          rcases hi : ctx.interrupt () with ⟨val, pay⟩ | _
          · by_cases hv : val.isSome = true
            · simp only [hv, ↓reduceIte, hdv.1, true_and]
            · simp only [hv, Bool.false_eq_true, ↓reduceIte, and_false]
          · simp only [and_false, ↓reduceIte]
        rw [hX]
        simp only [AbstractMultiview.InterruptWakeTransitionOk, hasp,
          hav, hnn, hsize, Option.map_none, Option.isNone_none, true_and]
        rcases hi : ctx.interrupt () with ⟨val, pay⟩ | _
        · by_cases hv : val.isSome = true
          · simp [hv, hdv.1]
          · simp [hv]
        · simp
    rw [hvp]
    refine ⟨?_, rfl, rfl⟩
    simp only [Option.isNone_map, Option.isSome_map]
  | message created src msg presigs =>
    have hnt : ∀ t, (EnumeratedNetwork.LocalTransition.message created src msg presigs :
        EnumeratedNetwork.LocalTransition Nonce) ≠ .timeout t := fun t h => by cases h
    obtain ⟨d1, d2, d3⟩ :=
        rn_abs_nextNodeLocal_fields _ _ _ _ atr dest ctx _ rfl hnt
    have hitv := rn_it_vproof args h2 dest ctx _ hloc hdv qy hqy h0 hn0
    have hav :
        anode.vproof = ((args.st.nodes[dest]!.get! 0).get!.vproof).map (·.1) :=
        b3
    simp only [r]
    rw [d1, d2, d3, hasp]
    have hnoop : ∀ g,
        (transitionV args.crypto args.codec args.tr args.ctx0 args.qy 0).base =
        .global g →
        (nextNodeView args (Dafny.IMap.get args.st.extra 0 h0) ctx qy
          args.st.nodes[dest]!.get! 0).start = anode.start ∧
        (nextNodeView args (Dafny.IMap.get args.st.extra 0 h0) ctx qy
          args.st.nodes[dest]!.get! 0).time = anode.time ∧
        (nextNodeView args (Dafny.IMap.get args.st.extra 0 h0) ctx qy
          args.st.nodes[dest]!.get! 0).vproof.map (·.1) =
        AbstractMultiview.nextNodeViewProof
          (interpretPrivateCall args.pcall0 args.codec)
          args.crypto args.codec (AbstractMultiview.proxy ctx.unseal_
            (interpretPrivateCall args.pcall0 args.codec) args.crypto
              ast anode) atr ∧
        anode.vproof = AbstractMultiview.nextNodeViewProof
          (interpretPrivateCall args.pcall0
          args.codec) args.crypto args.codec
            (AbstractMultiview.proxy ctx.unseal_
            (interpretPrivateCall args.pcall0 args.codec) args.crypto ast
              anode) atr := by
      intro g hg
      rw [rn_nextNodeView_global args _ ctx qy _ 0 g hg hn0]
      have hva : AbstractMultiview.nextNodeViewProof
          (interpretPrivateCall args.pcall0 args.codec)
          args.crypto args.codec (AbstractMultiview.proxy ctx.unseal_
            (interpretPrivateCall args.pcall0 args.codec) args.crypto
              ast anode) atr =
          anode.vproof := by
        unfold AbstractMultiview.nextNodeViewProof
        rw [hg] at hitv
        simp only [hasp, atr, hitv, AbstractMultiview.InterruptWakeTransitionOk,
          false_and, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
        split_ifs <;> rfl
      rw [hva, b1, b2, ← hav]
      exact ⟨rfl, rfl, rfl, rfl⟩
    rcases hdc : args.codec.dec msg with _ | ⟨mview, vmsg⟩
    · rw [rn_baseV_message_none _ _ _ qy dest ctx created src msg presigs hdc]
          at hb0
      obtain ⟨e1, e2, e3, e4⟩ := hnoop _ hb0
      rw [e1, e2, e3, ← e4]
      refine ⟨?_, rfl, rfl⟩
      split_ifs with hc
      · rcases hx : anode.vproof with _ | v <;> simp [hx] at hc
      · rfl
    · by_cases hm0 : mview = 0
      · subst hm0
        rw [rn_baseV_message _ _ _ qy dest ctx created src msg presigs 0 vmsg
          hdc, ite_eq_left rfl] at hb0
        rw [rn_nextNodeView_local args _ ctx qy _ 0 _ _ _ hb0]
        obtain ⟨c1, c2, c3⟩ :=
            rn_nextNodeLocal_fields _ _ _ _ _ dest _ _ hb0 hnt
        rw [hb0] at hitv
        simp only at hitv
        rw [rn_nextNodeView_local args _ ctx qy _ 0 _ _ _ hb0, c1] at hitv
        rw [c1, c2, c3, rn_proxy_node _ _ _ _ _ _ hn0]
        have hvp : AbstractMultiview.nextNodeViewProof
            (interpretPrivateCall args.pcall0 args.codec)
            args.crypto args.codec (AbstractMultiview.proxy ctx.unseal_
              (interpretPrivateCall args.pcall0 args.codec) args.crypto
                ast anode) atr =
            (AbstractView.nextNodeViewProof
              (args.pcall0 (JoinProgram.codecAt args.codec 0))
              args.crypto (JoinProgram.codecAt args.codec 0)
              (proxy (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
                (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
                  args.st.nodes[dest]!.get! 0)
              (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
                  0)).map (·.1) := by
          have hpn :=
            rn_proxy_node (args.pcall0 (JoinProgram.codecAt args.codec 0))
            args.st (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
              args.st.nodes[dest]!.get! 0 hn0
          unfold AbstractMultiview.nextNodeViewProof
          simp only [hasp, hav, Option.isSome_map, atr, hitv]
          by_cases hn : (args.st.nodes[dest]!.get! 0).get!.vproof.isSome = true
          · simp only [hn, ↓reduceIte]
            unfold AbstractView.nextNodeViewProof
            simp only [hpn, hn, ↓reduceIte]
          · simp only [hn, ↓reduceIte, Bool.false_eq_true,
              AbstractMultiview.InterruptWakeTransitionOk, false_and]
            have hnn :
                (proxy (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
                (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
                  args.st.nodes[dest]!.get!
                0).node.vproof.isNone = true := by rw [hpn]; simpa using hn
            by_cases hs : (AbstractView.nextNodeViewProof
              (args.pcall0 (JoinProgram.codecAt args.codec 0))
              args.crypto (JoinProgram.codecAt args.codec 0)
              (proxy (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
                (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
                  args.st.nodes[dest]!.get! 0)
              (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
                  0)).isSome = true
            · have hok :=
                  rn_nvp_zero_unseal_ok _ _ _ _ _ qy ctx dest created src msg
                  presigs hb0 hnn hs
              simp only at hok
              have hm : ((AbstractView.nextNodeViewProof
                  (args.pcall0 (JoinProgram.codecAt args.codec 0))
                  args.crypto (JoinProgram.codecAt args.codec 0)
                  (proxy (args.pcall0 (JoinProgram.codecAt args.codec 0))
                    args.st (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
                      args.st.nodes[dest]!.get! 0)
                  (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
                      0)).map (·.1)).get! =
                  (AbstractView.nextNodeViewProof
                      (args.pcall0 (JoinProgram.codecAt args.codec 0))
                  args.crypto (JoinProgram.codecAt args.codec 0)
                  (proxy (args.pcall0 (JoinProgram.codecAt args.codec 0))
                    args.st (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
                      args.st.nodes[dest]!.get! 0)
                  (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
                      0)).get!.1 := by
                revert hs
                generalize AbstractView.nextNodeViewProof _ _ _ _ _ = x
                intro hs; rcases x with _ | x
                · simp at hs
                · rfl
              rw [hm]
              simp only [hs, hok, and_self, ↓reduceIte]
            · simp only [hs]
              simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
                Option.isNone_iff_eq_none] at hs hn
              rw [hs, hn]; rfl
        rw [hvp, b1, b2, hav]
        refine ⟨?_, rfl, rfl⟩
        simp only [Option.isNone_map, Option.isSome_map]
      · rw [rn_baseV_message _ _ _ qy dest ctx created src msg presigs mview
            vmsg hdc] at hb0
        rw [ite_eq_right (fun h => hm0 h.symm),
          ite_eq_right (fun h => Nat.succ_ne_zero mview h.symm)] at hb0
        obtain ⟨e1, e2, e3, e4⟩ := hnoop _ hb0
        rw [e1, e2, e3, ← e4]
        refine ⟨?_, rfl, rfl⟩
        split_ifs with hc
        · rcases hx : anode.vproof with _ | v <;> simp [hx] at hc
        · rfl

theorem rn_nextExtraView_params {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query)
    (nodes : List (Option Node)) (node : Node)
    (extra : AbstractView.ExtraState P) (view : View) :
    (nextExtraView args ctx qy nodes node extra view).params =
      extra.params := by
  unfold nextExtraView AbstractView.nextExtra
  simp only
  split <;> rfl

theorem rn_interpretExtra_params {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h0 : Dafny.IMap.Mem st.extra 0) : (interpretExtra pcall0 codec st).params =
      { leader0 := (Dafny.IMap.get st.extra 0 h0).params.leader0,
        duration0 := (Dafny.IMap.get st.extra 0 h0).params.duration0 } := by
  simp only [interpretExtra, interpretExtraHelper, h0, ↓reduceDIte]

theorem rn_interpretExtra_committed0 {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) :
    (interpretExtra pcall0 codec st).committed0 =
      decide (AllNodesCommitted st.nodes 0) := by
  simp only [interpretExtra, interpretExtraHelper]
  split <;> rfl

theorem rn_interpretExtra_committable {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h0 : Dafny.IMap.Mem st.extra 0) :
    (interpretExtra pcall0 codec st).committable =
      if CommittableView st.nodes
        (pickFirstCommittableView st.nodes 0 (anyDormantView st.nodes))
      then some (decide (∃ h : Dafny.IMap.Mem st.extra
          (pickFirstCommittableView st.nodes 0 (anyDormantView st.nodes)),
        (Dafny.IMap.get st.extra _ h).send.isSome = true ∧
        (Dafny.IMap.get st.extra _ h).send.get!.1.isSome = true))
      else none := by
  simp only [interpretExtra, interpretExtraHelper, h0, ↓reduceDIte]

theorem rn_it_priv {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h : QueryValidity args) :
    (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy).priv = interpretPrivate (next args) := by
  unfold interpretTransition interpretTransitionHelper
  simp only [rn_it_args args h]
  split_ifs <;> (try split) <;> rfl

theorem rn_it_committed0 {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h : QueryValidity args) :
    (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr
      args.qy).committed0 = decide (AllNodesCommitted (next args).nodes 0) := by
  unfold interpretTransition interpretTransitionHelper
  simp only [rn_it_args args h]
  rw [← rn_interpretExtra_committed0 args.pcall0 args.codec (next args)]
  split_ifs <;> (try split) <;> rfl

theorem rn_abs_nextExtra_fields {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    let r := AbstractMultiview.nextExtra pcall crypto codec st tr
    r.params = st.extra.params ∧ r.priv = tr.abs.priv ∧
    r.committed0 =
      (st.extra.committed0 || (r.committable.isSome && tr.abs.committed0)) := by
  intro r
  obtain ⟨b, a⟩ := tr
  simp only at hb
  subst hb
  exact ⟨rfl, rfl, rfl⟩

theorem rn_nextExtraView_cstable_local {M P Nonce : Type}
    (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node)
    (extra : AbstractView.ExtraState P)
    (view : View) (d : Nat) (vctx : ViewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce) (hb :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy view).base =
      .local_ d vctx l') :
    (nextExtraView args ctx qy args.st.nodes node extra view).cstable =
      decide (AbstractView.NextCommitProtocolStable
        (proxy (args.pcall0 (JoinProgram.codecAt args.codec view)) args.st extra
          args.st.nodes node view)
        (transitionV args.crypto args.codec args.tr args.ctx0
            args.qy view)) := by
  unfold nextExtraView AbstractView.nextExtra
  simp only [hb]

theorem rn_nextExtraView_global {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query)
    (nodes : List (Option Node)) (node : Node)
    (extra : AbstractView.ExtraState P) (view : View)
    (g : EnumeratedNetwork.GlobalTransition)
    (hb : (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
        view).base = .global g) :
    nextExtraView args ctx qy nodes node extra view = extra := by
  unfold nextExtraView AbstractView.nextExtra
  simp only [hb]
  rfl

theorem rn_interpretExtra_pstable {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h0 : Dafny.IMap.Mem st.extra 0) :
    (interpretExtra pcall0 codec st).pstable =
      (Dafny.IMap.get st.extra 0 h0).cstable := by
  simp only [interpretExtra, interpretExtraHelper, h0, ↓reduceDIte]

theorem rn_it_pstable {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h : QueryValidity args) (h0 : Dafny.IMap.Mem args.st.extra 0) :
    (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy).pstable =
      match (transitionV args.crypto args.codec args.tr args.ctx0
          args.qy 0).base with
      | .local_ .. =>
          (interpretExtra args.pcall0 args.codec (next args)).pstable
      | .global _ => (Dafny.IMap.get args.st.extra 0 h0).cstable := by
  unfold interpretTransition interpretTransitionHelper
  simp only [rn_it_args args h]
  have h0' : ¬ ¬ Dafny.IMap.Mem args.st.extra 0 := not_not.mpr h0
  simp only [h0', ↓reduceDIte]
  have hc : ProofBuilder.treeOverNatContext0 (@AbstractView.spec P M Nonce) =
      args.ctx0 := h.2.2.symm
  simp only [hc]
  rcases
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy 0).base with
    g | ⟨d, c, l⟩ <;> rfl

theorem rn_interpretExtra_fields0 {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h0 : Dafny.IMap.Mem st.extra 0) :
    (interpretExtra pcall0 codec st).committing =
      ((Dafny.IMap.get st.extra 0 h0).committing && decide
          (ExtraCommitting st)) := by
  simp only [interpretExtra, interpretExtraHelper, h0, ↓reduceDIte]

theorem rn_abs_nextExtra_pstable {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    (AbstractMultiview.nextExtra pcall crypto codec st tr).pstable =
      decide (AbstractMultiview.NextProtocolStable st tr) := by
  obtain ⟨b, a⟩ := tr
  simp only at hb
  subst hb
  rfl

theorem rnCertRead_some_zero (node : Node) (b : View)
    (hm : Dafny.IMap.Mem node 0) (hc : (node 0).get!.ccert.isSome = true) :
    (rnCertRead node b).isSome = true := by
  have hp : pickFirstNodeCertView node 0 b = 0 := by
    rw [MultiviewRestriction.pickFirstNodeCertView.eq_def]; split_ifs <;>
        simp_all
  unfold rnCertRead
  simp only [hp, hm, hc, and_self, ↓reduceIte, Option.isSome_some]

theorem rn_ast_node_get {M P : Type} (codec : Codec.Bytes (View × M))
    (pcall0 : PrePrivateCall M P) (st : State P) (i : Nat) :
    (ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0) interpretNode
      st).nodes[i]! = st.nodes[i]!.map (interpretNode codec st i) := by
  rw [rn_ast_nodes, rn_semi_nodes_get]

theorem rn_all_committed_zero {M P : Type} (codec : Codec.Bytes (View × M))
    (pcall0 : PrePrivateCall M P) (st : State P)
    (h : AllNodesCommitted st.nodes 0) : AbstractMultiview.AllNodesCommitted
      (ProofBuilder.semiInterpretStateExtra codec
        (interpretExtra pcall0) interpretNode st).nodes := by
  intro id
  rw [AbstractMultiview.nodeCommitted_iff]
  rintro ⟨hid, hs⟩
  rw [rn_ast_nodes, rn_semi_nodes_length] at hid
  rw [rn_ast_node_get] at hs ⊢
  rcases hn : st.nodes[id]! with _ | node
  · rw [hn] at hs; simp at hs
  · simp only [Option.map_some, Option.get!_some]
    have hid' : id < st.nodes.length ∧ st.nodes[id]!.isSome = true :=
        ⟨hid, by rw [hn]; rfl⟩
    obtain ⟨hm, hc⟩ := h id hid'
    rw [hn, Option.get!_some] at hm hc
    rw [rn_interpretNode_ccert _ _ _ _ hm]
    exact rnCertRead_some_zero node _ hm hc

theorem rn_noNodesTimedOut_zero {M P : Type} (codec : Codec.Bytes (View × M))
    (pcall0 : PrePrivateCall M P) (st : State P) (hv : ViewsInNodes st.nodes 0)
    (h0 : Dafny.IMap.Mem st.extra 0)
    (hp0 : (Dafny.IMap.get st.extra 0 h0).params.view = 0) :
    AbstractMultiview.NoNodesTimedOut st.time
      (ProofBuilder.semiInterpretStateExtra codec
        (interpretExtra pcall0) interpretNode st).extra
      (ProofBuilder.semiInterpretStateExtra codec
        (interpretExtra pcall0) interpretNode st).nodes ↔
    NoNodesTimedOut st.time (Dafny.IMap.get st.extra 0 h0) st.nodes 0 := by
  unfold AbstractMultiview.NoNodesTimedOut NoNodesTimedOut
  refine forall_congr' (fun id => not_congr ?_)
  unfold NodeTimedOut
  rw [AbstractMultiview.nodeTimedOut_iff]
  rw [rn_ast_extra, rn_interpretExtra_params _ _ _ h0, rn_ast_nodes,
      rn_semi_nodes_length, rn_semi_nodes_get, hp0]
  simp only
  rcases hn : st.nodes[id]! with _ | node
  · simp
  · simp only [Option.map_some, Option.isSome_some, Option.get!_some, true_and]
    constructor
    · rintro ⟨hid, hvp, ht⟩
      have hm : Dafny.IMap.Mem node 0 := by
        have := hv id ⟨hid, by rw [hn]; rfl⟩; rwa [hn] at this
      obtain ⟨b1, -, b3⟩ := rn_interpretNode_fields codec st id node hm
      rw [b3, Option.isSome_map] at hvp
      rw [b1] at ht
      exact ⟨hid, hm, hvp, ht⟩
    · rintro ⟨hid, hm, hvp, ht⟩
      obtain ⟨b1, -, b3⟩ := rn_interpretNode_fields codec st id node hm
      rw [b3, Option.isSome_map, b1]
      exact ⟨hid, hvp, ht⟩

theorem reachable_node_nextExtra_protocolStable {M P Nonce : Type}
    (args : NextArgs M P Nonce) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : QueryValidity args) (h3 : Invar' args.pcall0 args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hp : PartialInvar args.pcall0 args.codec args.st) (hg : RnAGate args ctx) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args

    dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
    →
    let asp := AbstractMultiview.proxy ctx.unseal_
      (interpretPrivateCall args.pcall0 args.codec)
      args.crypto ast ast.nodes[dest]!.get!
    (interpretExtra args.pcall0 args.codec st').pstable =
      (AbstractMultiview.nextExtra (interpretPrivateCall args.pcall0 args.codec)
        args.crypto args.codec asp atr).pstable := by
  intro ast atr st' hdv asp
  have hdv0 : dest < args.st.nodes.length ∧
      args.st.nodes[dest]!.isSome = true := by
    have e1 := hdv.1
    have e2 := hdv.2
    simp only [ast, rn_ast_nodes, rn_semi_nodes_length, rn_semi_nodes_get]
        at e1 e2
    refine ⟨e1, ?_⟩
    rcases h : args.st.nodes[dest]! with _ | n
    · rw [h] at e2; simp at e2
    · rfl
  obtain ⟨qy, hqy⟩ := rn_query_some args h2 dest ctx l hloc hdv0
  have h0 : Dafny.IMap.Mem args.st.extra 0 := (h1.1 0).1
  have h0' : Dafny.IMap.Mem (next args).extra 0 := (h3.1 0).1
  obtain ⟨hx', hex⟩ := rn_nextExtra_at args 0 h0 dest ctx l hloc hdv0 qy hqy
  show (interpretExtra args.pcall0 args.codec (next args)).pstable = _
  rw [rn_interpretExtra_pstable _ _ _ h0', rn_abs_nextExtra_pstable _ _ _ _ _
      dest ctx l hloc]
  have hpst : asp.extra.pstable = (Dafny.IMap.get args.st.extra 0 h0).cstable :=
    rn_interpretExtra_pstable args.pcall0 args.codec args.st h0
  have hitp := rn_it_pstable args h2 h0
  rw [hex]
  unfold AbstractMultiview.NextProtocolStable
  simp only [atr, hpst, hloc]
  rcases htrv :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy 0).base with
    g | ⟨d, vctx, l'⟩
  ·
    rw [htrv] at hitp
    simp only at hitp
    rw [rn_nextExtraView_global args ctx qy _ _ _ 0 g htrv, hitp]
    by_cases hc : (Dafny.IMap.get args.st.extra 0 h0).cstable = true
    · simp [hc]
    · simp [hc]
  · rw [htrv] at hitp
    simp only at hitp
    simp only [hitp, rn_interpretExtra_pstable _ _ _ h0', hex]
    have hvctx := (rn_baseV_local_ctx args.crypto args.codec args.ctx0 qy dest
      ctx l 0 d vctx l'
      (by rw [rn_transitionV_base, hloc, hqy] at htrv; exact htrv)).2
    subst hvctx
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    by_cases hC : (Dafny.IMap.get args.st.extra 0 h0).cstable = true ∧
        (asp.xz.active || !(asp.xz.committed && asp.extra.committed0) &&
          asp.extra.committing) = true
    swap
    · rw [ite_eq_right hC]
    rw [ite_eq_left hC]
    obtain ⟨hcst, hact⟩ := hC
    have hpi : PartialInvar args.pcall0 args.codec args.st := hp
    have hvcn' := hg.1
    have hvce := hg.2
    have hz :=
        viewZeroContextOk_from_abstract args h1 dest ctx l hloc ⟨hvcn', hvce⟩
    obtain ⟨hh0, hstep⟩ :=
      viewContext_step args 0 h1 hpi.1 h2 dest ctx l hloc hdv0.1 hdv0.2 qy hqy
      (fun _ => hz)
    simp only [htrv] at hstep
    obtain ⟨hvce0, hvcn0⟩ := hstep
    have hp0 : (Dafny.IMap.get args.st.extra 0 h0).params.view = 0 :=
        (h1.1 0).2.2
    have hvin0 : ViewsInNodes args.st.nodes 0 := (h1.1 0).2.1
    have hactv : ((MultiviewRestriction.proxy
        (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
        (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
          args.st.nodes[dest]!.get! 0).xz.active ||
        (!(MultiviewRestriction.proxy
          (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
          (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
            args.st.nodes[dest]!.get! 0).xz.committed
          &&
            (MultiviewRestriction.proxy
              (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
          (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
            args.st.nodes[dest]!.get! 0).extra.committing)) = true := by
      have e1 : asp.xz.active = decide (NoNodesTimedOut args.st.time
          (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes 0) := by
        simp only [asp, AbstractMultiview.proxy_old,
            AbstractMultiview.summarize]
        exact decide_eq_decide.mpr
            (rn_noNodesTimedOut_zero args.codec args.pcall0
            args.st hvin0 h0 hp0)
      have e2 :
          asp.extra.committed0 = decide (AllNodesCommitted args.st.nodes 0) :=
        rn_interpretExtra_committed0 args.pcall0 args.codec args.st
      have e3 : asp.extra.committing =
          ((Dafny.IMap.get args.st.extra 0 h0).committing &&
          decide (ExtraCommitting args.st)) :=
        (rn_interpretExtra_fields0 args.pcall0 args.codec args.st h0)
      have e4 : AllNodesCommitted args.st.nodes 0 →
          asp.xz.committed = true := by
        intro hac
        simp only [asp, AbstractMultiview.proxy_old,
            AbstractMultiview.summarize, decide_eq_true_eq]
        exact rn_all_committed_zero args.codec args.pcall0 args.st hac
      simp only [MultiviewRestriction.proxy, summarize]
      rw [e1, e3] at hact
      by_cases hac : AllNodesCommitted args.st.nodes 0
      · rw [e4 hac, e2] at hact
        simp only [hac, decide_true, Bool.and_true, Bool.not_true,
          Bool.false_and, Bool.or_false] at hact
        simp [hact]
      · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at hact ⊢
        rcases hact with a | ⟨-, b, -⟩
        · left; exact a
        · right; exact ⟨hac, b⟩
    have hle : asp.leaderok = (MultiviewRestriction.proxy
        (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
        (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
          args.st.nodes[dest]!.get! 0).leaderok := by
      simp only [asp, AbstractMultiview.proxy_old, MultiviewRestriction.proxy,
                 AbstractMultiview.leader, ast, rn_ast_extra,
        rn_ast_nodes, rn_semi_nodes_length, rn_semi_nodes_get,
        rn_interpretExtra_params args.pcall0 args.codec args.st h0,
          Option.isSome_map]
    have hPv : AbstractView.PerturbCommitProtocolStable
        (MultiviewRestriction.proxy
          (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
          (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
            args.st.nodes[dest]!.get! 0)
        (transitionV args.crypto args.codec args.tr args.ctx0 args.qy 0) →
        AbstractMultiview.PerturbProtocolStable asp
          { base := .local_ dest ctx l,
            abs := interpretTransition args.pcall0 args.cparams args.crypto
              args.codec args.st args.tr args.qy } := by
      have hb0 : baseV args.crypto args.codec (.local_ dest ctx l)
          args.ctx0 (some qy) 0 = .local_ d (rnKctx qy ctx 0) l' := by
        rw [rn_transitionV_base, hloc, hqy] at htrv; exact htrv
      unfold AbstractView.PerturbCommitProtocolStable
          AbstractMultiview.PerturbProtocolStable
      simp only [htrv, hle]
      intro hp
      rcases hp with a | a
      · left; exact a
      right
      cases l with
      | timeout t =>
        rw [rn_baseV_timeout] at hb0
        injection hb0 with e1 e2 e3
        subst e3
        simp at a
      | interrupt =>
        rw [rn_baseV_interrupt, ite_eq_left rfl] at hb0
        injection hb0 with e1 e2 e3
        subst e3
        right
        simp only [true_and, false_and, false_or] at a ⊢
        simp only [rnKctx, MultiviewImplementation.preprepareContext,
          MultiviewImplementation.interruptImpl] at a
        rcases hi : ctx.interrupt () with ⟨val, pay⟩ | _
        · rw [hi] at a
          by_cases hv : val.isSome = true
          · simp [hv]
          · simp [hv] at a
        · rw [hi] at a; simp at a
      | message created src msg presigs =>
        rcases hdc : args.codec.dec msg with _ | ⟨mview, vmsg⟩
        · rw [rn_baseV_message_none _ _ _ qy dest ctx created src msg
              presigs hdc] at hb0
          cases hb0
        · rw [rn_baseV_message _ _ _ qy dest ctx created src msg presigs mview
              vmsg hdc] at hb0
          by_cases hm0 : 0 = mview
          · rw [ite_eq_left hm0] at hb0
            injection hb0 with e1 e2 e3
            subst e3
            left
            simp only [true_and, false_and, or_false] at a ⊢
            obtain ⟨-, hsv, -⟩ := (h1.2.2.2 0 h0 (h1.1 1).1).1
            have hsv' := hsv ⟨rfl, a⟩
            show (interpretExtra args.pcall0 args.codec args.st).send.isSome =
                true
            rw [rn_interpretExtra_send args.pcall0 args.codec args.st h0]
            simp only [MultiviewRestriction.proxy] at a
            have hn :
                ¬ ((Dafny.IMap.get args.st.extra 0 h0).send.isNone = true ∨
                (Dafny.IMap.get args.st.extra 0 h0).send.get!.1.isNone =
                  true) := by
              rintro (b | b)
              · simp_all
              · simp_all
            rw [ite_eq_right hn]; rfl
          · rw [ite_eq_right hm0,
                ite_eq_right (fun h => Nat.succ_ne_zero mview h.symm)] at hb0
            cases hb0
    rw [rn_nextExtraView_cstable_local args ctx qy _ _ 0 d _ l' htrv]
    have hcond : (MultiviewRestriction.proxy
        (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.st
        (Dafny.IMap.get args.st.extra 0 h0) args.st.nodes
          args.st.nodes[dest]!.get! 0).extra.cstable = true ∧ _ :=
      ⟨hcst, hactv⟩
    simp only [decide_eq_true_iff]
    unfold AbstractView.NextCommitProtocolStable
    simp only [htrv]
    rw [ite_eq_left hcond]
    constructor
    · intro h; right; right; exact h
    · rintro (h | h | h)
      · left; exact h
      · right; left; exact fun hp => h (hPv hp)
      · exact h

theorem rn_cg_it_committing {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h : QueryValidity args) (h0 : Dafny.IMap.Mem args.st.extra 0) :
    (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy).committing =
        (interpretExtra args.pcall0 args.codec (next args)).committing := by
  unfold interpretTransition interpretTransitionHelper
  simp only [rn_it_args args h]
  have h0' : ¬ ¬ Dafny.IMap.Mem args.st.extra 0 := not_not.mpr h0
  simp only [h0', ↓reduceDIte]
  split <;> rfl

theorem rn_cg_abs_committing {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    let r := AbstractMultiview.nextExtra pcall crypto codec st tr
    (r.committing = true ↔ (st.stable = true ∧ st.extra.pstable = true ∧
        AbstractMultiview.NextProtocolStable st tr ∧
        (st.extra.send.isNone = true ∧ r.send.isSome = true ∧
            r.send.get!.2.isSome = true) ∧
        AbstractMultiview.DelayOk st.delay
          (ProtocolDefinitions.duration st.extra.params.duration0 st.size 0) ∧
        st.xz.sync = true ∧ st.xz.csync = true ∧ st.xz.active = true) ∨
      (st.stable = true ∧ st.extra.committing = true) ∨
      tr.abs.committing = true) := by
  intro r
  obtain ⟨b, a⟩ := tr
  simp only at hb
  subst hb
  simp only [r, AbstractMultiview.nextExtra, decide_eq_true_eq]

theorem rn_cg_view_committing_n {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node)
    (extra : AbstractView.ExtraState P)
    (view : View) (d : Nat) (vctx : ViewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce) (hb :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy view).base =
      .local_ d vctx l') (hst : args.st.stable = true)
    (hcs : extra.cstable = true)
    (hcs' : (nextExtraView args ctx qy args.st.nodes node extra view).cstable =
        true) (hns : extra.send.isNone = true ∧
      (nextExtraView args ctx qy args.st.nodes node extra view).send.isSome =
        true ∧ (nextExtraView args ctx qy args.st.nodes node extra
          view).send.get!.2.isSome = true)
    (hdel : AbstractView.DelayOk args.st.delay
      (ProtocolDefinitions.duration extra.params.duration0 args.st.nodes.length
          extra.params.view))
    (hsync : NodesSynchronized args.st.time args.st.delay args.st.nodes view)
    (hact : NoNodesTimedOut args.st.time extra args.st.nodes view) :
    (nextExtraView args ctx qy args.st.nodes node extra view).committing =
      true := by
  unfold nextExtraView AbstractView.nextExtra at *
  simp only [hb] at *
  simp only [decide_eq_true_eq] at *
  left
  exact ⟨hst, hcs, hcs', hns, hdel, by simp [proxy, summarize, hsync],
    by simp [proxy, summarize, hact]⟩

theorem rn_cg_view_committing_s {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node)
    (extra : AbstractView.ExtraState P)
    (view : View) (d : Nat) (vctx : ViewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce) (hb :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy view).base =
      .local_ d vctx l') (hst : args.st.stable = true)
    (hc : extra.committing = true) :
    (nextExtraView args ctx qy args.st.nodes node extra view).committing =
      true := by
  unfold nextExtraView AbstractView.nextExtra at *
  simp only [hb] at *
  simp only [decide_eq_true_eq] at *
  right; left
  exact ⟨hst, hc⟩

theorem rn_cg_node_view_shape {M P Nonce : Type} (args : NextArgs M P Nonce)
    (extra : AbstractView.ExtraState P) (ctx : MultiviewAPI.Context)
    (qy : Query) (node : Node) (view : View) (hm : Dafny.IMap.Mem node view) :
    (node view).get!.time ≤ (nextNodeView args extra ctx qy node view).time ∧
    (nextNodeView args extra ctx qy node view).start =
      if (node view).get!.vproof.isNone = true ∧
        (nextNodeView args extra ctx qy node view).vproof.isSome = true
      then (node view).get!.time else (node view).get!.start := by
  refine ⟨rn_nextNodeView_time args extra ctx qy node view hm, ?_⟩
  rcases hb : (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
      view).base with
    g | ⟨d, vctx, l'⟩
  · rw [rn_nextNodeView_global args extra ctx qy node view g hb hm]
    have : ¬ ((node view).get!.vproof.isNone = true ∧
        (node view).get!.vproof.isSome = true) := by rintro ⟨a, b⟩; simp_all
    rw [ite_eq_right this]
  · rw [rn_nextNodeView_local args extra ctx qy node view d vctx l' hb]
    have e :=
      rn_proxy_node (args.pcall0 (JoinProgram.codecAt args.codec view)) args.st
      extra args.st.nodes node view hm
    cases l' with
    | timeout t =>
      obtain ⟨a, b, -⟩ := rn_nextNodeLocal_timeout_fields _ _ _ _ _ d vctx t hb
      rw [a, b, e]
      have : ¬ ((node view).get!.vproof.isNone = true ∧
          (node view).get!.vproof.isSome = true) := by rintro ⟨a, b⟩; simp_all
      rw [ite_eq_right this]
    | _ =>
      obtain ⟨a, b, -⟩ := rn_nextNodeLocal_fields _ _ _ _ _ d vctx _ hb
        (by intro t h; cases h)
      rw [a, b, e]

theorem rn_cg_timed_out_back (vn vn' : List (Option AbstractView.Node))
    (dest : Nat) (T D : Time) (params : AbstractView.Parameters)
    (n n' : AbstractView.Node)
    (hlen : vn'.length = vn.length) (hoff : ∀ i, i ≠ dest → vn'[i]! = vn[i]!)
    (hd : vn[dest]! = some n) (hd' : vn'[dest]! = some n')
    (hstart : n'.start = if n.vproof.isNone = true ∧ n'.vproof.isSome = true then n.time
      else n.start) (hsync : T ≤ n.time + D + 1)
    (hdel : D < ProtocolDefinitions.duration params.duration0
        vn.length params.view)
    (id : Nat) (h : AbstractView.NodeTimedOut T params vn' id) :
    AbstractView.NodeTimedOut T params vn id := by
  rw [AbstractView.nodeTimedOut_iff] at h ⊢
  obtain ⟨hid, hs, hv, ht⟩ := h
  rw [hlen] at hid ht
  by_cases hi : id = dest
  · subst hi
    rw [hd'] at hs hv ht
    simp only [Option.get!_some] at hv ht
    refine ⟨hid, by rw [hd]; rfl, ?_⟩
    rw [hd]; simp only [Option.get!_some]
    by_cases hn : n.vproof.isNone = true
    · rw [hstart, ite_eq_left (show _ from ⟨hn, hv⟩)] at ht
      exfalso
      unfold Time at *
      omega
    · rw [hstart, ite_eq_right (fun x => hn x.1)] at ht
      simp only [Option.isNone_iff_eq_none] at hn
      exact ⟨Option.isSome_iff_ne_none.mpr hn, ht⟩
  · rw [hoff id hi] at hs hv ht
    exact ⟨hid, hs, hv, ht⟩

theorem rn_cg_sync_step (vn vn' : List (Option AbstractView.Node)) (dest : Nat)
    (T D : Time) (n n' : AbstractView.Node)
    (hlen : vn'.length = vn.length) (hoff : ∀ i, i ≠ dest → vn'[i]! = vn[i]!)
    (hd : vn[dest]! = some n) (hd' : vn'[dest]! = some n')
    (ht : n.time ≤ n'.time) (h : ∀ id, id < vn.length ∧ vn[id]!.isSome = true →
        T ≤ vn[id]!.get!.time + D + 1) :
    ∀ id, id < vn'.length ∧ vn'[id]!.isSome = true →
      T ≤ vn'[id]!.get!.time + D + 1 := by
  intro id ⟨hid, hs⟩
  rw [hlen] at hid
  by_cases hi : id = dest
  · subst hi
    have := h id ⟨hid, by rw [hd]; rfl⟩
    rw [hd] at this; rw [hd']; simp only [Option.get!_some] at this ⊢
    unfold Time at *; omega
  · rw [hoff id hi] at hs ⊢
    exact h id ⟨hid, hs⟩

theorem rn_cg_committed_step (vn vn' : List (Option AbstractView.Node))
    (dest : Nat) (n n' : AbstractView.Node)
    (hlen : vn'.length = vn.length) (hoff : ∀ i, i ≠ dest → vn'[i]! = vn[i]!)
    (hd : vn[dest]! = some n) (hd' : vn'[dest]! = some n')
    (hc : n.ccert.isSome = true → n'.ccert.isSome = true)
    (h : AbstractView.AllNodesCommitted vn) :
      AbstractView.AllNodesCommitted vn' := by
  replace h := (AbstractView.allNodesCommitted_iff _).1 h
  rw [AbstractView.allNodesCommitted_iff]
  intro id ⟨hid, hs⟩
  rw [hlen] at hid
  by_cases hi : id = dest
  · subst hi
    have := h id ⟨hid, by rw [hd]; rfl⟩
    rw [hd] at this; rw [hd']; simp only [Option.get!_some]
                at this ⊢; exact hc this
  · rw [hoff id hi] at hs ⊢
    exact h id ⟨hid, hs⟩

theorem rn_cg_vnodes {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hdv0 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy)
    (h0 : Dafny.IMap.Mem args.st.extra 0) :
    Dafny.IMap.Mem args.st.nodes[dest]!.get! 0 ∧
    (ProofBuilder.nodesOverNat (next args).nodes 0).length =
      (ProofBuilder.nodesOverNat args.st.nodes 0).length ∧
    (∀ i, i ≠ dest → (ProofBuilder.nodesOverNat (next args).nodes 0)[i]! =
      (ProofBuilder.nodesOverNat args.st.nodes 0)[i]!) ∧
    (ProofBuilder.nodesOverNat args.st.nodes 0)[dest]! =
      some (args.st.nodes[dest]!.get! 0).get! ∧
    (ProofBuilder.nodesOverNat (next args).nodes 0)[dest]! =
      some (nextNodeView args (Dafny.IMap.get args.st.extra 0 h0) ctx qy
        args.st.nodes[dest]!.get! 0) := by
  have hvin : ViewsInNodes args.st.nodes 0 := (h1.1 0).2.1
  have hvin' : ViewsInNodes (next args).nodes 0 := (h3.1 0).2.1
  have hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! 0 := hvin dest hdv0
  have hg := rn_nextNodes_get args dest ctx l hloc hdv0 qy hqy
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · rw [mv_nodesOverNat_length, mv_nodesOverNat_length, (hg 0).1]
  · intro i hi
    rw [mv_nodesOverNat_bang _ 0 hvin', mv_nodesOverNat_bang _ 0 hvin, (hg i).2,
        ite_eq_right hi]
  · rw [mv_nodesOverNat_bang _ 0 hvin]
    rcases hn : args.st.nodes[dest]! with _ | m
    · rw [hn] at hdv0; simp at hdv0
    · rfl
  · rw [mv_nodesOverNat_bang _ 0 hvin', (hg dest).2, ite_eq_left rfl]
    simp only [Option.map_some]
    rw [rn_nextNode_mem_of args ctx qy _ 0 h0 hm, Option.get!_some]

theorem rn_cg_sync_zero {M P : Type} (codec : Codec.Bytes (View × M))
    (pcall0 : PrePrivateCall M P) (st : State P)
    (h : AbstractMultiview.NodesSynchronized st.time st.delay
      (ProofBuilder.semiInterpretStateExtra codec
        (interpretExtra pcall0) interpretNode
        st).nodes) : NodesSynchronized st.time st.delay st.nodes 0 := by
  intro id ⟨hid, hs, hm⟩
  have := (AbstractMultiview.nodeSynchronizedAt_iff _ _ _ _).1 (h id)
  have hl : (ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0) interpretNode st).nodes.length =
        st.nodes.length := by rw [rn_ast_nodes, rn_semi_nodes_length]
  rw [hl, rn_ast_node_get] at this
  obtain ⟨node, hn⟩ := Option.isSome_iff_exists.mp hs
  rw [hn] at this hm ⊢
  simp only [Option.map_some, Option.isSome_some, Option.get!_some] at this hm ⊢
  obtain ⟨b1, b2, b3⟩ := rn_interpretNode_fields codec st id node hm
  have := this ⟨hid, trivial⟩
  simp only [b1, b2, b3, Option.isSome_map] at this
  unfold AbstractMultiview.synchronizationTolerance at this
  unfold AbstractView.synchronizationTolerance
  exact this

theorem rn_cg_clockSync_zero {M P : Type} (codec : Codec.Bytes (View × M))
    (pcall0 : PrePrivateCall M P) (st : State P) (hv : ViewsInNodes st.nodes 0)
    (h : AbstractMultiview.ClockSync st.time st.delay
      (ProofBuilder.semiInterpretStateExtra codec
        (interpretExtra pcall0) interpretNode
        st).nodes) : ViewNodeSync st 0 := by
  intro id ⟨hid, hs⟩
  have := (AbstractMultiview.clockSyncAt_iff _ _ _ _).1 (h id)
  have hl : (ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0) interpretNode st).nodes.length =
        st.nodes.length := by rw [rn_ast_nodes, rn_semi_nodes_length]
  rw [hl, rn_ast_node_get] at this
  rw [mv_nodesOverNat_length] at hid
  rw [mv_nodesOverNat_bang _ 0 hv] at hs ⊢
  rw [Option.isSome_map] at hs
  obtain ⟨node, hn⟩ := Option.isSome_iff_exists.mp hs
  rw [hn] at this ⊢
  simp only [Option.map_some, Option.isSome_some, Option.get!_some] at this ⊢
  have hm :
      Dafny.IMap.Mem node 0 := by have := hv id ⟨hid, by rw [hn]; rfl⟩;
                                   rwa [hn] at this
  obtain ⟨-, b2, -⟩ := rn_interpretNode_fields codec st id node hm
  rw [← b2]; exact this ⟨hid, trivial⟩

theorem rn_cg_timed_out_convert {P : Type} (time : Time)
    (extra : AbstractView.ExtraState P)
    (nodes : List (Option Node)) (view : View)
    (h1 : ViewsInNodes nodes view) (id : Nat)
    (h : AbstractView.NodeTimedOut time extra.params
        (ProofBuilder.nodesOverNat nodes view) id) :
    NodeTimedOut time extra nodes id view := by
  unfold NodeTimedOut
  rw [AbstractView.nodeTimedOut_iff] at h
  have := mv_node_cond_and nodes view h1 id (fun n => n.vproof.isSome = true ∧
    n.start + ProtocolDefinitions.duration extra.params.duration0 nodes.length
      extra.params.view < time)
  simp only [mv_nodesOverNat_length] at this h
  simpa only [and_assoc] using this.mpr h

theorem rn_cg_extraCommitting_step {M P Nonce : Type}
    (args : NextArgs M P Nonce) (h1 : Invar' args.pcall0 args.codec args.st)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hdv0 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy) (h0 : Dafny.IMap.Mem args.st.extra 0)
    (hsync : ViewNodeSync args.st 0)
    (hto : ∀ id, AbstractView.NodeTimedOut args.st.time
      (Dafny.IMap.get args.st.extra 0 h0).params
      (ProofBuilder.nodesOverNat args.st.nodes 0) id →
      AbstractView.AllNodesCommitted
        (ProofBuilder.nodesOverNat args.st.nodes 0))
    (hdel : args.st.delay < ProtocolDefinitions.duration
      (Dafny.IMap.get args.st.extra 0 h0).params.duration0
        args.st.nodes.length 0)
    (hcc : (args.st.nodes[dest]!.get! 0).get!.ccert.isSome = true →
      (nextNodeView args (Dafny.IMap.get args.st.extra 0 h0) ctx qy
        args.st.nodes[dest]!.get!
        0).ccert.isSome = true) : ExtraCommitting (next args) := by
  obtain ⟨hm, hlen, hoff, hd, hd'⟩ :=
      rn_cg_vnodes args h1 h3 dest ctx l hloc hdv0 qy hqy h0
  obtain ⟨htime, hstart⟩ :=
    rn_cg_node_view_shape args (Dafny.IMap.get args.st.extra 0 h0) ctx qy
    args.st.nodes[dest]!.get! 0 hm
  obtain ⟨et, ed, -⟩ := rn_next_local_time args dest ctx l hloc
  obtain ⟨hx', hex⟩ := rn_nextExtra_at args 0 h0 dest ctx l hloc hdv0 qy hqy
  have hparams : (Dafny.IMap.get (next args).extra 0 hx').params =
      (Dafny.IMap.get args.st.extra 0 h0).params := by
        rw [hex, rn_nextExtraView_params]
  have hp0 : (Dafny.IMap.get args.st.extra 0 h0).params.view = 0 := (h1.1 0).2.2
  have hsd : args.st.time ≤ (args.st.nodes[dest]!.get! 0).get!.time +
      args.st.delay + 1 := by
    have := hsync dest
    simp only [ViewNodeSyncAt] at this
    rw [hd] at this
    exact this ⟨by rw [mv_nodesOverNat_length]; exact hdv0.1, rfl⟩
  have hdel' : args.st.delay < ProtocolDefinitions.duration
      (Dafny.IMap.get args.st.extra 0 h0).params.duration0
      (ProofBuilder.nodesOverNat args.st.nodes 0).length
      (Dafny.IMap.get args.st.extra 0 h0).params.view := by
    rw [mv_nodesOverNat_length, hp0]; exact hdel
  refine ⟨?_, ?_, ⟨hx', ?_⟩⟩
  · rintro id hm' ⟨-, ht'⟩
    have hpp : (Dafny.IMap.get (next args).extra 0 hm').params =
        (Dafny.IMap.get args.st.extra 0 h0).params := hparams
    rw [hpp, et] at ht'
    have hb :=
      rn_cg_timed_out_back _ _ dest args.st.time args.st.delay _ _ _ hlen
      hoff hd hd' hstart hsd hdel' id ht'
    exact rn_cg_committed_step _ _ dest _ _ hlen hoff hd hd' hcc (hto id hb)
  · intro id
    simp only [ViewNodeSyncAt]
    rw [et, ed]
    exact rn_cg_sync_step _ _ dest _ _ _ _ hlen hoff hd hd' htime
        (fun i hi => hsync i hi) id
  · rw [hparams, ed, (rn_nextNodes_get args dest ctx l hloc hdv0 qy hqy 0).1]
    exact hdel

theorem reachable_node_nextExtra_committing {M P Nonce : Type}
    (args : NextArgs M P Nonce) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : QueryValidity args) (h3 : Invar' args.pcall0 args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hp : PartialInvar args.pcall0 args.codec args.st) (hg : RnAGate args ctx) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args

    dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
    →
    let asp := AbstractMultiview.proxy ctx.unseal_
      (interpretPrivateCall args.pcall0 args.codec)
      args.crypto ast ast.nodes[dest]!.get!
    (interpretExtra args.pcall0 args.codec st').committing =
      (AbstractMultiview.nextExtra (interpretPrivateCall args.pcall0 args.codec)
        args.crypto args.codec asp atr).committing := by
  intro ast atr st' hdv asp
  have hdv0 : dest < args.st.nodes.length ∧
      args.st.nodes[dest]!.isSome = true := by
    have e1 := hdv.1
    have e2 := hdv.2
    simp only [ast, rn_ast_nodes, rn_semi_nodes_length, rn_semi_nodes_get]
        at e1 e2
    refine ⟨e1, ?_⟩
    rcases h : args.st.nodes[dest]! with _ | n
    · rw [h] at e2; simp at e2
    · rfl
  obtain ⟨qy, hqy⟩ := rn_query_some args h2 dest ctx l hloc hdv0
  have h0 : Dafny.IMap.Mem args.st.extra 0 := (h1.1 0).1
  obtain ⟨hx', hex⟩ := rn_nextExtra_at args 0 h0 dest ctx l hloc hdv0 qy hqy
  have hp0 : (Dafny.IMap.get args.st.extra 0 h0).params.view = 0 := (h1.1 0).2.2
  have hvin0 : ViewsInNodes args.st.nodes 0 := (h1.1 0).2.1
  have hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! 0 := hvin0 dest hdv0
  have hL : (interpretExtra args.pcall0 args.codec st').committing =
      ((nextExtraView args ctx qy args.st.nodes args.st.nodes[dest]!.get!
        (Dafny.IMap.get args.st.extra 0 h0) 0).committing &&
        decide (ExtraCommitting (next args))) := by
    rw [(rn_interpretExtra_fields0 args.pcall0 args.codec (next args) hx'), hex]
  have hIT := rn_cg_it_committing args h2 h0
  have hA := rn_cg_abs_committing (interpretPrivateCall args.pcall0 args.codec)
    args.crypto args.codec asp atr dest ctx l hloc
  simp only at hA
  rw [Bool.eq_iff_iff, hA]
  constructor
  · intro h; right; right; show atr.abs.committing = true
    simp only [atr]; rw [hIT]; exact h
  suffices hmain : asp.stable = true ∧
      (asp.extra.committing = true ∨
        (asp.extra.pstable = true ∧
          AbstractMultiview.NextProtocolStable asp atr ∧
          (asp.extra.send.isNone = true ∧
            (AbstractMultiview.nextExtra
              (interpretPrivateCall args.pcall0 args.codec) args.crypto
              args.codec asp atr).send.isSome = true ∧
            (AbstractMultiview.nextExtra
              (interpretPrivateCall args.pcall0 args.codec) args.crypto
              args.codec asp atr).send.get!.2.isSome = true) ∧
          AbstractMultiview.DelayOk asp.delay
            (ProtocolDefinitions.duration asp.extra.params.duration0 asp.size
                0) ∧
          asp.xz.sync = true ∧ asp.xz.csync = true ∧ asp.xz.active = true)) →
      (interpretExtra args.pcall0 args.codec st').committing = true by
    rintro (hn | hs | ht)
    · exact hmain ⟨hn.1, Or.inr hn.2⟩
    · exact hmain ⟨hs.1, Or.inl hs.2⟩
    · simp only [atr] at ht; rw [hIT] at ht; exact ht
  rintro ⟨hstab, hcase⟩
  rw [hL]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hpi : PartialInvar args.pcall0 args.codec args.st := hp
  have hvcn' := hg.1
  have hvceA := hg.2
  have hz :=
      viewZeroContextOk_from_abstract args h1 dest ctx l hloc ⟨hvcn', hvceA⟩
  obtain ⟨hh0, hstep⟩ :=
    viewContext_step args 0 h1 hpi.1 h2 dest ctx l hloc hdv0.1 hdv0.2 qy hqy
    (fun _ => hz)
  have hstst : args.st.stable = true := hstab
  have hasc : asp.extra.committing =
      ((Dafny.IMap.get args.st.extra 0 h0).committing &&
      decide (ExtraCommitting args.st)) :=
    (rn_interpretExtra_fields0 args.pcall0 args.codec args.st h0)
  have hsend' := reachable_node_nextExtra_send args h1 h2 h3 dest ctx l hloc hdv
  simp only at hsend'
  rw [rn_interpretExtra_send _ _ _ hx', hex] at hsend'
  have haspsend : asp.extra.send = _ :=
      rn_interpretExtra_send args.pcall0 args.codec args.st h0
  rcases htrv :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy 0).base with
    g | ⟨d, vctx, l'⟩
  ·
    have hNG := rn_nextExtraView_global args ctx qy args.st.nodes
      args.st.nodes[dest]!.get! (Dafny.IMap.get args.st.extra 0 h0) 0 g htrv
    rw [hNG]
    rcases hcase with hc | ⟨-, -, ⟨hsn, hrs, -⟩, -⟩
    · rw [hasc] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hc0, hV, hS, ⟨hh, hD⟩⟩ := hc
      refine ⟨hc0, rn_cg_extraCommitting_step args h1 h3 dest ctx l hloc
        hdv0 qy hqy h0 hS (fun id ht => hV id h0 ⟨hc0, ht⟩) hD ?_⟩
      intro hc
      rw [rn_nextNodeView_global args _ ctx qy _ 0 g htrv hm]
      exact hc
    · exfalso
      rw [← hsend', hNG] at hrs
      rw [haspsend] at hsn
      split_ifs at hsn hrs <;> simp_all
  · have hvctx := (rn_baseV_local_ctx args.crypto args.codec args.ctx0 qy dest
      ctx l 0 d vctx l'
      (by rw [rn_transitionV_base, hloc, hqy] at htrv; exact htrv)).2
    subst hvctx
    simp only [htrv] at hstep
    obtain ⟨hvce0, hvcn0⟩ := hstep
    have hcc : (args.st.nodes[dest]!.get! 0).get!.ccert.isSome = true →
        (nextNodeView args (Dafny.IMap.get args.st.extra 0 h0) ctx qy
          args.st.nodes[dest]!.get! 0).ccert.isSome = true := by
      intro hc
      rw [rn_nextNodeView_ccert_keep args ctx qy _ _ 0 hm (Or.inl hc)]
      exact hc
    rcases
        hcase with hc
                    | ⟨hpst, hNPS, ⟨hsn, hrs, hrs2⟩, hdelA, hsyncA, hcsyncA, hactA⟩
    · rw [hasc] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hc0, hV, hS, ⟨hh, hD⟩⟩ := hc
      exact ⟨rn_cg_view_committing_s args ctx qy _ _ 0 d _ l' htrv hstst hc0,
        rn_cg_extraCommitting_step args h1 h3 dest ctx l hloc hdv0 qy hqy h0 hS
          (fun id ht => hV id h0 ⟨hc0, ht⟩) hD hcc⟩
    · have hcs : (Dafny.IMap.get args.st.extra 0 h0).cstable = true := by
        rw [← rn_interpretExtra_pstable args.pcall0 args.codec args.st h0];
            exact hpst
      have hcs' :
          (nextExtraView args ctx qy args.st.nodes args.st.nodes[dest]!.get!
          (Dafny.IMap.get args.st.extra 0 h0) 0).cstable = true := by
        have hps := reachable_node_nextExtra_protocolStable args h1 h2 h3
            dest ctx l hloc hp hg hdv
        simp only at hps
        rw [rn_interpretExtra_pstable _ _ _ hx', hex,
          rn_abs_nextExtra_pstable _ _ _ _ _ dest ctx l hloc] at hps
        rw [hps]; exact decide_eq_true hNPS
      have hsv := (h1.2.2.2 0 h0 (h1.1 1).1).1.2.1
      have hns : (Dafny.IMap.get args.st.extra 0 h0).send.isNone = true ∧
          (nextExtraView args ctx qy args.st.nodes args.st.nodes[dest]!.get!
            (Dafny.IMap.get args.st.extra 0 h0) 0).send.isSome = true ∧
          (nextExtraView args ctx qy args.st.nodes args.st.nodes[dest]!.get!
            (Dafny.IMap.get args.st.extra 0 h0) 0).send.get!.2.isSome =
              true := by
        rw [← hsend'] at hrs hrs2
        rw [haspsend] at hsn
        refine ⟨?_, ?_, ?_⟩
        · rcases hs0 : (Dafny.IMap.get args.st.extra 0 h0).send with _ | v
          · rfl
          · exfalso
            have := hsv ⟨rfl, by rw [hs0]; rfl⟩
            rw [hs0] at this hsn
            obtain ⟨a, b⟩ := v
            cases a <;> simp_all
        · rcases hs0 :
            (nextExtraView args ctx qy args.st.nodes args.st.nodes[dest]!.get!
            (Dafny.IMap.get args.st.extra 0 h0) 0).send with _ | v
          · rw [hs0] at hrs; simp at hrs
          · rfl
        · rcases hs0 :
            (nextExtraView args ctx qy args.st.nodes args.st.nodes[dest]!.get!
            (Dafny.IMap.get args.st.extra 0 h0) 0).send with _ | v
          · rw [hs0] at hrs; simp at hrs
          · rw [hs0] at hrs2 hrs
            simp only [Option.get!_some]
            by_cases hc : v.1.isNone = true
            · simp [hc] at hrs
            · simp only [Option.isNone_some, hc, Option.get!_some] at hrs2
              exact hrs2
      have e2 : asp.size = args.st.nodes.length := by
        simp only [asp, AbstractMultiview.proxy_old, ast, rn_ast_nodes,
            rn_semi_nodes_length]
      have e3 : asp.extra.params.duration0 =
          (Dafny.IMap.get args.st.extra 0 h0).params.duration0 := by
        show (interpretExtra args.pcall0 args.codec args.st).params.duration0 =
            _
        rw [rn_interpretExtra_params _ _ _ h0]
      have hdelA' :
          AbstractMultiview.DelayOk args.st.delay (ProtocolDefinitions.duration
          (Dafny.IMap.get args.st.extra 0 h0).params.duration0
            args.st.nodes.length 0) := by
        rw [← e2, ← e3]; exact hdelA
      have hdelV :
          AbstractView.DelayOk args.st.delay (ProtocolDefinitions.duration
          (Dafny.IMap.get args.st.extra 0 h0).params.duration0
            args.st.nodes.length
          (Dafny.IMap.get args.st.extra 0 h0).params.view) := by
        rw [hp0]
        unfold AbstractMultiview.DelayOk at hdelA'
        unfold AbstractView.DelayOk AbstractView.delayLowerBound
            AbstractView.synchronizationTolerance
        unfold AbstractMultiview.synchronizationTolerance at hdelA'
        exact hdelA'
      have hdelay : args.st.delay < ProtocolDefinitions.duration
          (Dafny.IMap.get args.st.extra 0 h0).params.duration0
            args.st.nodes.length 0 := by
        unfold AbstractMultiview.DelayOk at hdelA'
        unfold Time at *
        omega
      have hsyncV :
          NodesSynchronized args.st.time args.st.delay args.st.nodes 0 :=
        rn_cg_sync_zero args.codec args.pcall0 args.st (by
          have := hsyncA
          simp only [asp, AbstractMultiview.proxy_old,
            AbstractMultiview.summarize, decide_eq_true_eq] at this
          exact this)
      have hactV :
          NoNodesTimedOut args.st.time (Dafny.IMap.get args.st.extra 0 h0)
          args.st.nodes 0 :=
        (rn_noNodesTimedOut_zero args.codec args.pcall0 args.st hvin0 h0 hp0).mp
          (by
          have := hactA
          simp only [asp, AbstractMultiview.proxy_old,
            AbstractMultiview.summarize, decide_eq_true_eq] at this
          exact this)
      have hcsyncV : ViewNodeSync args.st 0 :=
        rn_cg_clockSync_zero args.codec args.pcall0 args.st hvin0 (by
          have := hcsyncA
          simp only [asp, AbstractMultiview.proxy_old,
            AbstractMultiview.summarize, decide_eq_true_eq] at this
          exact this)
      exact ⟨rn_cg_view_committing_n args ctx qy _ _ 0 d _ l' htrv hstst
          hcs hcs' hns hdelV hsyncV hactV,
        rn_cg_extraCommitting_step args h1 h3 dest ctx l hloc hdv0
          qy hqy h0 hcsyncV
          (fun id ht => absurd
            (rn_cg_timed_out_convert args.st.time _ args.st.nodes 0 hvin0 id ht)
            (hactV id)) hdelay hcc⟩

theorem rn_cb_abs_committable {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    let r := AbstractMultiview.nextExtra pcall crypto codec st tr
    r.committable =
      if st.extra.committable.isSome = true then
        st.extra.committable
      else if tr.abs.committable.isSome = true then
        if ¬ st.xz.started = true then
          st.extra.committable
        else if r.send.isNone = true ∧ st.xz.active = true then
          st.extra.committable
        else
          some (r.send.isSome &&
              (tr.abs.committable.get! || (st.stable && r.committing)))
      else
        tr.abs.committable := by
  intro r
  obtain ⟨b, a⟩ := tr
  simp only at hb
  subst hb
  rfl

theorem rn_cb_it_committable {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h : QueryValidity args) (h0 : Dafny.IMap.Mem args.st.extra 0) :
    (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy).committable =
        (interpretExtra args.pcall0 args.codec (next args)).committable := by
  unfold interpretTransition interpretTransitionHelper
  simp only [rn_it_args args h]
  have h0' : ¬ ¬ Dafny.IMap.Mem args.st.extra 0 := not_not.mpr h0
  simp only [h0', ↓reduceDIte]
  split <;> rfl

theorem rn_cb_committable_keep {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (hqs : args.qy.isSome = true)
    (hpi : PartialInvar args.pcall0 args.codec args.st)
    (hpi' : PartialInvar args.pcall0 args.codec (next args)) (b : Bool)
    (hE : (interpretExtra args.pcall0 args.codec args.st).committable =
        some b) :
    (interpretExtra args.pcall0 args.codec (next args)).committable =
      some b := by
  have hE0 := hE
  have h0 := (h1.1 0).1
  rw [rn_interpretExtra_committable _ _ _ h0] at hE
  split_ifs at hE with hcc
  generalize pickFirstCommittableView args.st.nodes 0
      (anyDormantView args.st.nodes) = cv at hcc
  obtain ⟨hxc, hnc, -⟩ := h1.1 cv
  have hxc1 := (h1.1 (cv+1)).1
  have hsc : (Dafny.IMap.get args.st.extra cv hxc).send.isSome = true :=
    (h1.2.2.2 cv hxc hxc1).1.2.2.1 ((convert_committableView _ _ hnc).1 hcc)
  obtain ⟨-, -, he⟩ :=
      mvf8_committable_facts args.pcall0 args.codec args.st cv h1
      hpi hxc hcc hsc
  have hcc' := committableView_stable_alternate args cv h1 h2 h3 hcc hqs
  obtain ⟨hxc', hk⟩ := pv_send_keep args h1.1 cv hxc hsc
  have e := simplify_next' args h1.1 h2
  revert hxc' hk; rw [← e]; intro hxc' hk
  have hsc' : (Dafny.IMap.get (next args).extra cv hxc').send.isSome =
      true := by rw [hk]; exact hsc
  obtain ⟨hs', -, he'⟩ :=
    mvf8_committable_facts args.pcall0 args.codec (next args) cv h3 hpi' hxc'
    hcc' hsc'
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hs'
  rw [hb']
  rw [hb', hk] at he'
  rw [hE0] at he
  have hh := he.trans he'.symm
  simp only [Option.get!_some] at hh
  cases b <;> cases b' <;> simp at hh ⊢

theorem reachable_node_nextExtra_committable {M P Nonce : Type}
    (args : NextArgs M P Nonce) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : QueryValidity args) (h3 : Invar' args.pcall0 args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hp : PartialInvar args.pcall0 args.codec args.st) (hg : RnAGate args ctx) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args
    let lhs := interpretExtra args.pcall0 args.codec st'

    dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
    →
    let asp := AbstractMultiview.proxy ctx.unseal_
      (interpretPrivateCall args.pcall0 args.codec)
      args.crypto ast ast.nodes[dest]!.get!
    let rhs :=
      AbstractMultiview.nextExtra (interpretPrivateCall args.pcall0 args.codec)
      args.crypto args.codec asp atr
    lhs.committable = rhs.committable := by
  intro ast atr st' lhs hdv asp rhs
  have hdv0 : dest < args.st.nodes.length ∧
      args.st.nodes[dest]!.isSome = true := by
    have e1 := hdv.1
    have e2 := hdv.2
    simp only [ast, rn_ast_nodes, rn_semi_nodes_length, rn_semi_nodes_get]
        at e1 e2
    refine ⟨e1, ?_⟩
    rcases h : args.st.nodes[dest]! with _ | n
    · rw [h] at e2; simp at e2
    · rfl
  obtain ⟨qy, hqy⟩ := rn_query_some args h2 dest ctx l hloc hdv0
  have hqs : args.qy.isSome = true := by rw [hqy]; rfl
  have h0 : Dafny.IMap.Mem args.st.extra 0 := (h1.1 0).1
  have h0' : Dafny.IMap.Mem (next args).extra 0 := (h3.1 0).1
  have hITc : atr.abs.committable = lhs.committable :=
      rn_cb_it_committable args h2 h0
  have hr := rn_cb_abs_committable (interpretPrivateCall args.pcall0 args.codec)
    args.crypto args.codec asp atr dest ctx l hloc
  simp only at hr
  show lhs.committable = rhs.committable
  rw [hr]
  have hpi : PartialInvar args.pcall0 args.codec args.st := hp
  have hpi' : PartialInvar args.pcall0 args.codec (next args) :=
    partialInvar_next_local args h1 h2 h3 dest ctx l hloc hp hg.1 hg.2
  have haE : asp.extra = interpretExtra args.pcall0 args.codec args.st := rfl
  rcases hE : asp.extra.committable with _ | b
  swap
  · simp only [Option.isSome_some, ↓reduceIte]
    rw [haE] at hE
    exact rn_cb_committable_keep args h1 h2 h3 hqs hpi hpi' b hE
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [hITc]
  rcases hL : lhs.committable with _ | b'
  · rfl
  simp only [Option.isSome_some, ↓reduceIte, Option.get!_some]
  have hL0 := hL
  simp only [lhs, st'] at hL
  rw [rn_interpretExtra_committable _ _ _ h0'] at hL
  split_ifs at hL with hcc'
  generalize hcvd : pickFirstCommittableView (next args).nodes 0
    (anyDormantView (next args).nodes) = cv' at hcc'
  obtain ⟨hstarted, hact⟩ :=
    committableView_someNodeStarted args cv' h1 h2 h3 dest ctx l hloc
    hdv0.1 hdv0.2 hcc' hpi.1
  have hsend := reachable_node_nextExtra_send args h1 h2 h3 dest ctx l hloc hdv
  have hcomm := reachable_node_nextExtra_committing args h1 h2 h3 dest ctx
        l hloc hp hg hdv
  simp only at hsend hcomm
  obtain ⟨hxc', hnc', -⟩ := h3.1 cv'
  have hxc1' := (h3.1 (cv'+1)).1
  have hsc' : (Dafny.IMap.get (next args).extra cv' hxc').send.isSome = true :=
    (h3.2.2.2 cv' hxc' hxc1').1.2.2.1
      ((convert_committableView _ _ hnc').1 hcc')
  obtain ⟨-, hsimp, heq⟩ :=
    mvf8_committable_facts args.pcall0 args.codec (next args) cv' h3 hpi'
    hxc' hcc' hsc'
  rw [hL0] at hsimp heq
  simp only [Option.get!_some] at hsimp heq
  have hstA : asp.xz.started = true := by
    simp only [asp, AbstractMultiview.proxy_old, AbstractMultiview.summarize,
        decide_eq_true_eq]
    exact hstarted
  simp only [hstA, not_true_eq_false, ↓reduceIte]
  rw [← hsend, ← hcomm]
  by_cases hb : b' = true
  · have hs := hsimp hb
    have hn :
        ¬ ((interpretExtra args.pcall0 args.codec (next args)).send.isNone =
        true ∧ asp.xz.active = true) := by
      rintro ⟨a, -⟩; rw [Option.isNone_iff_eq_none] at a; rw [a] at hs; cases hs
    simp only [hn, ↓reduceIte, hs, hb, Bool.true_or, Bool.and_self]
  have hb : b' = false := by simpa using hb
  subst hb
  simp only [Bool.false_eq_true, ↓reduceIte] at heq
  have hcv0 : cv' ≠ 0 := by
    intro hz
    subst hz
    have hv0 := (h3.2.2.2 0 hxc' hxc1').1.2.1 ⟨rfl, hsc'⟩
    rw [← heq] at hv0
    cases hv0
  have hpos : cv' > 0 := Nat.pos_of_ne_zero hcv0
  have hnact : asp.xz.active = false := by
    simp only [asp, AbstractMultiview.proxy_old, AbstractMultiview.summarize,
        decide_eq_false_iff_not]
    exact hact hpos
  simp only [hnact, Bool.false_eq_true, and_false, ↓reduceIte, Bool.false_or]
  congr 1
  rcases hsS :
      (interpretExtra args.pcall0 args.codec (next args)).send with _ | sv
  · rfl
  simp only [Option.isSome_some, Bool.true_and]
  by_contra hc
  have hc' : asp.stable = true ∧
      (interpretExtra args.pcall0 args.codec (next args)).committing =
        true := by
    revert hc
    cases asp.stable <;>
      cases (interpretExtra args.pcall0 args.codec (next args)).committing <;>
        simp
  obtain ⟨hstab, hcm⟩ := hc'
  rw [(rn_interpretExtra_fields0 args.pcall0 args.codec (next args) h0')] at hcm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcm
  obtain ⟨hc0, hEC⟩ := hcm
  have hstab' : (next args).stable = true := by
    rw [(rn_next_local_time args dest ctx l hloc).2.2]; exact hstab
  have hcv00 := previous_view_committing_send args.pcall0 args.codec (next args)
    0 cv' h3 hpi'.1 hEC.1 hpos h0' hxc' hsc' hc0 hstab' hpi'.2.2
  have hbd :=
      mvf8_sent_below_bound args.pcall0 args.codec (next args) cv' h3 hxc' hsc'
  obtain ⟨-, hle⟩ := mvf8_first_committable (next args).nodes 0
    (anyDormantView (next args).nodes) hcv00 (Nat.lt_trans hpos hbd)
  rw [hcvd] at hle
  exact absurd hle (Nat.not_le.mpr hpos)

theorem reachable_node_nextExtra {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args)
    (h3 : Invar args.pcall0 args.crypto args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hp : PartialInvar args.pcall0 args.codec args.st) (hg : RnAGate args ctx) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args

    dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
    →
    let asp := AbstractMultiview.proxy ctx.unseal_
      (interpretPrivateCall args.pcall0 args.codec)
      args.crypto ast ast.nodes[dest]!.get!
    interpretExtra args.pcall0 args.codec st' =
      (AbstractMultiview.nextExtra (interpretPrivateCall args.pcall0 args.codec)
        args.crypto args.codec asp atr) := by
  intro ast atr st' hdv asp
  have h1' : Invar' args.pcall0 args.codec args.st := h1.1
  have h3' : Invar' args.pcall0 args.codec (next args) := h3.1
  have hdv0 : dest < args.st.nodes.length ∧
      args.st.nodes[dest]!.isSome = true := by
    have e1 := hdv.1
    have e2 := hdv.2
    simp only [ast, rn_ast_nodes, rn_semi_nodes_length, rn_semi_nodes_get]
        at e1 e2
    refine ⟨e1, ?_⟩
    rcases h : args.st.nodes[dest]! with _ | n
    · rw [h] at e2; simp at e2
    · rfl
  obtain ⟨qy, hqy⟩ := rn_query_some args h2 dest ctx l hloc hdv0
  have h0 : Dafny.IMap.Mem args.st.extra 0 := (h1'.1 0).1
  have h0' : Dafny.IMap.Mem (next args).extra 0 := (h3'.1 0).1
  have hsend :=
      reachable_node_nextExtra_send args h1' h2 h3' dest ctx l hloc hdv
  have hcomm := reachable_node_nextExtra_committable args h1' h2 h3' dest ctx
      l hloc h1.2 hg hdv
  have hcing := reachable_node_nextExtra_committing args h1' h2 h3' dest ctx l
      hloc h1.2 hg hdv
  have hps := reachable_node_nextExtra_protocolStable args h1' h2 h3'
      dest ctx l hloc h1.2 hg hdv
  obtain ⟨r1, r2, r3⟩ :=
    rn_abs_nextExtra_fields (interpretPrivateCall args.pcall0 args.codec)
    args.crypto args.codec asp atr dest ctx l hloc
  have hext : ∀ a b :
      AbstractMultiview.ExtraState (Private P), a.params = b.params →
      a.priv = b.priv → a.send = b.send → a.committed0 = b.committed0 →
      a.committable = b.committable → a.committing = b.committing →
      a.pstable = b.pstable → a = b := by
    intro a b e1 e2 e3 e4 e5 e6 e7; cases a; cases b; simp_all
  apply hext _ _ ?_ ?_ hsend ?_ hcomm hcing hps
  ·
    rw [r1]
    show _ = (interpretExtra args.pcall0 args.codec args.st).params
    rw [rn_interpretExtra_params _ _ _ h0, rn_interpretExtra_params _ _ _ h0']
    obtain ⟨hx', hex⟩ := rn_nextExtra_at args 0 h0 dest ctx l hloc hdv0 qy hqy
    have hpp : (Dafny.IMap.get (next args).extra 0 h0').params =
        (Dafny.IMap.get args.st.extra 0 h0).params := by
      rw [hex, rn_nextExtraView_params]
    rw [hpp]
  · rw [r2, rn_interpretExtra_priv]
    exact (rn_it_priv args h2).symm
  ·
    rw [r3, rn_interpretExtra_committed0]
    have hpi : PartialInvar args.pcall0 args.codec args.st := h1.2
    have hpi' : PartialInvar args.pcall0 args.codec (next args) :=
      partialInvar_next_local args h1' h2 h3' dest ctx l hloc hpi hg.1 hg.2
    have hasp :
        asp.extra.committed0 = decide (AllNodesCommitted args.st.nodes 0) :=
      rn_interpretExtra_committed0 args.pcall0 args.codec args.st
    have hac :
        atr.abs.committed0 = decide (AllNodesCommitted (next args).nodes 0) :=
      rn_it_committed0 args h2
    rw [hasp, hac, ← hcomm]
    by_cases hA' : AllNodesCommitted (next args).nodes 0
    ·
      have hlen' : dest < (next args).nodes.length ∧
          (next args).nodes[dest]!.isSome = true := by
        obtain ⟨hl, hg⟩ :=
            rn_nextNodes_get args dest ctx l hloc hdv0 qy hqy dest
        rw [hl, hg, ite_eq_left rfl]; exact ⟨hdv0.1, rfl⟩
      obtain ⟨hm0, hc0⟩ := hA' dest hlen'
      have hvin' : ViewsInNodes (next args).nodes 0 := (h3'.1 0).2.1
      obtain ⟨lo, go⟩ := rn_over_nat_get (next args).nodes 0 hvin' dest hlen'
      have hpv := (hpi'.1 0 h0').2 dest ⟨lo, by rw [go]; rfl⟩
      rw [go] at hpv
      simp only [Option.get!_some] at hpv
      obtain ⟨-, -, -, -, h5, -⟩ := hpv
      have hcv1 := (h5 hc0).1
      have hcv := (convert_committableView (next args).nodes 0 hvin').mpr hcv1
      have hpk : pickFirstCommittableView (next args).nodes 0
          (anyDormantView (next args).nodes) = 0 := by
        rw [MultiviewRestriction.pickFirstCommittableView.eq_def]
        split_ifs <;> rfl
      have hsome : (interpretExtra args.pcall0 args.codec
          (next args)).committable.isSome = true := by
        rw [rn_interpretExtra_committable _ _ _ h0', hpk, ite_eq_left hcv]; rfl
      simp [hA', hsome]
    · have hA : ¬ AllNodesCommitted args.st.nodes 0 := fun h =>
        hA' (all_nodes_next_committed args 0 h1' h2 h3' h)
      simp [hA', hA]

theorem rn_next_local_no_cert_ccert {M P Nonce : Type}
    (args : NextArgs M P Nonce) (id : NodeID)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h5 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h6 : id ≠ dest ∨
      (match l with
       | .message _ _ msg _ => (args.codec.dec msg).isNone = true
       | _ => True))
    (hp : PartialInvar args.pcall0 args.codec args.st)
    (hg : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true →
      RnAGate args ctx) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args

    (interpretNode args.codec st' id st'.nodes[id]!.get!).ccert =
      (AbstractMultiview.nextNode
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto
        args.codec ast atr id (interpretNode args.codec args.st id
            args.st.nodes[id]!.get!)).ccert := by
  intro ast atr st'
  have hvs := h1.1
  have hvs' := h3.1
  have hlen' : (next args).nodes.length = args.st.nodes.length ∧
      ((next args).nodes[id]!.isSome = true) := by
    by_cases hdv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · obtain ⟨qy, hqy⟩ := rn_query_some args h2 dest ctx l hloc hdv
      obtain ⟨hl, hg⟩ := rn_nextNodes_get args dest ctx l hloc hdv qy hqy id
      refine ⟨hl, ?_⟩
      rw [hg]; split_ifs
      · rfl
      · exact h5.2
    · have := (rn_next_local_nodes_none args dest ctx l hloc (Or.inr hdv)).1
      rw [this]; exact ⟨rfl, h5.2⟩
  have hid' : id < (next args).nodes.length := hlen'.1 ▸ h5.1
  have hm0' : Dafny.IMap.Mem (next args).nodes[id]!.get! 0 :=
      (hvs' 0).2.1 id ⟨hid', hlen'.2⟩
  have hm0 : Dafny.IMap.Mem args.st.nodes[id]!.get! 0 := (hvs 0).2.1 id h5
  show (interpretNode args.codec (next args) id
      (next args).nodes[id]!.get!).ccert = _
  rw [rn_interpretNode_ccert _ _ _ _ hm0']
  have hanode :
      (interpretNode args.codec args.st id args.st.nodes[id]!.get!).ccert =
      rnCertRead args.st.nodes[id]!.get! (anyDormantView args.st.nodes) :=
    rn_interpretNode_ccert _ _ _ _ hm0
  by_cases hdv : dest < args.st.nodes.length ∧
      args.st.nodes[dest]!.isSome = true
  swap
  ·
    have hne : id ≠ dest := fun h => hdv (h ▸ h5)
    have hn := (rn_next_local_nodes_none args dest ctx l hloc (Or.inr hdv)).1
    unfold AbstractMultiview.nextNode
    simp only [atr, hloc, hne, ↓reduceIte]
    rw [hn, hanode]
  obtain ⟨qy, hqy⟩ := rn_query_some args h2 dest ctx l hloc hdv
  have hnc : id ≠ dest ∨
      ¬ AbstractMultiview.CommitReceiveTransitionOk args.codec
        (interpretPrivateCall args.pcall0 args.codec)
        (AbstractMultiview.proxy ctx.unseal_
          (interpretPrivateCall args.pcall0 args.codec)
          args.crypto (ProofBuilder.semiInterpretStateExtra args.codec
            (interpretExtra args.pcall0) interpretNode args.st)
          (interpretNode args.codec args.st id args.st.nodes[id]!.get!)) dest
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) ctx.unseal_ ∨
      (interpretNode args.codec args.st id
          args.st.nodes[id]!.get!).ccert.isSome = true := by
    rcases h6 with h | h
    · left; exact h
    · right; left
      cases l with
      | message created src msg presigs =>
        simp only at h
        simp [AbstractMultiview.CommitReceiveTransitionOk,
            EnumeratedNetwork.transitionEvent, h]
      | _ =>
         simp [AbstractMultiview.CommitReceiveTransitionOk,
          EnumeratedNetwork.transitionEvent]
  rw [rn_absNode_ccert args id dest ctx l hloc _ hnc, hanode]
  have hpi : PartialInvar args.pcall0 args.codec args.st := hp
  have hpv' := rn_gate_invar args h1 h2 h3 dest ctx l hloc hp (hg hdv)
  have hper : ∀ v, (Dafny.IMap.Mem args.st.nodes[id]!.get! v ↔
        Dafny.IMap.Mem (next args).nodes[id]!.get! v) ∧
      (Dafny.IMap.Mem args.st.nodes[id]!.get! v →
        (args.st.nodes[id]!.get! v).get!.ccert =
          ((next args).nodes[id]!.get! v).get!.ccert) := by
    intro v
    by_cases hid : id = dest
    · subst hid
      have hmv := (hvs v).2.1 id h5
      have hmv' := (hvs' v).2.1 id ⟨hid', hlen'.2⟩
      refine ⟨⟨fun _ => hmv', fun _ => hmv⟩, fun _ => ?_⟩
      obtain ⟨-, -, hnv⟩ :=
          rn_nextNode_at args v (hvs v).1 id ctx l hloc hdv qy hqy hmv
      rw [hnv]
      obtain ⟨hx', hex⟩ :=
          rn_nextExtra_at args v (hvs v).1 id ctx l hloc hdv qy hqy
      symm
      apply rn_nextNodeView_ccert_keep args ctx qy _ _ v hmv
      right
      rcases h6 with h | h
      · exact absurd rfl h
      · exact rn_transitionV_not_message args id ctx l hloc qy hqy h v
    · obtain ⟨-, hg⟩ := rn_nextNodes_get args dest ctx l hloc hdv qy hqy id
      simp only [hid, ↓reduceIte] at hg
      rw [hg]
      exact ⟨Iff.rfl, fun _ => rfl⟩
  have hbd : ∀ v, Dafny.IMap.Mem args.st.nodes[id]!.get! v →
      (args.st.nodes[id]!.get! v).get!.ccert.isSome = true →
      v < anyDormantView (next args).nodes ∧
        v < anyDormantView args.st.nodes := by
    intro v hm hc
    have hvp :=
      committed_node_has_viewProof args.pcall0 args.codec args.st id v h1
      hpi.1 h5.1 h5.2 hm hc
    have hm' := (hper v).1.mp hm
    have hc' : ((next args).nodes[id]!.get! v).get!.ccert.isSome = true :=
        (hper v).2 hm ▸ hc
    have hvp' := committed_node_has_viewProof args.pcall0 args.codec (next args)
      id v h3 hpv' hid' hlen'.2 hm' hc'
    exact ⟨rn_started_below_bound _ h3.2.1 id ⟨hid', hlen'.2⟩ v hm' hvp',
      rn_started_below_bound _ h1.2.1 id h5 v hm hvp⟩
  rw [← rnCertRead_congr _ _ _ (fun v => (hper v).1) (fun v => (hper v).2)]
  exact rnCertRead_bound _ _ _ hbd

theorem reachable_node_next_local_no_cert {M P Nonce : Type}
    (args : NextArgs M P Nonce) (id : NodeID)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h5 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h6 : id ≠ dest ∨
      (match l with
       | .message _ _ msg _ => (args.codec.dec msg).isNone = true
       | _ => True))
    (hp : PartialInvar args.pcall0 args.codec args.st)
    (hg : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true →
      RnAGate args ctx) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args

    (interpretNode args.codec st' id st'.nodes[id]!.get!).ccert =
      (AbstractMultiview.nextNode
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto
        args.codec ast atr id (interpretNode args.codec args.st id
            args.st.nodes[id]!.get!)).ccert :=
  rn_next_local_no_cert_ccert args id h1 h2 h3 dest ctx l hloc h5 h6 hp hg

theorem establish_unsealEquivalence {P M Nonce : Type}
    (unseal0 : MultiviewAPI.UnsealQ) (qy : Query) (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option MultiviewAPI.Parameters))
    (codec : Codec.Bytes (View × M)) (st : State P)
    (id : NodeID) (evt : Event) (h1 : Invar' pcall0 codec st) (h2 :
      let spec := @AbstractView.spec P M Nonce
      let qyp := ProofBuilder.TreeOverNatQueryValid spec crypto codec pcall0
      qyp st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (msg : Runtime.Message) (sigs : List Signature)
      (hevt : evt = .message msg sigs)
    (view : View) (vmsg : M) (hdec : codec.dec msg = some (view, vmsg)) :
    let apcall := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0) interpretNode st
    let anode := interpretNode codec st id st.nodes[id]!.get!
    let asp := AbstractMultiview.proxy unseal0 (apcall codec) crypto ast anode
    let vunseal := unsealAtView pcall0 codec view unseal0 asp.extra.priv
    let unseal_ := MultiviewImplementation.unsealImpl qy view unseal0
    AbstractView.UnsealEquivalent vunseal unseal_ := by
  intro apcall ast anode asp vunseal unseal_
  have hpriv : asp.extra.priv = interpretPrivate st :=
      rn_interpretExtra_priv pcall0 codec st
  show ∀ vp, vunseal vp () = unseal_ vp ()
  intro vp
  simp only [vunseal, unseal_, hpriv]
  by_cases hv0 : view = 0
  · subst hv0
    simp only [unsealAtView, MultiviewImplementation.unsealImpl, ↓reduceIte,
      MultiviewImplementation.unsealImplZero]
    rcases unseal0 vp () with _ | _ | v <;> rfl
  · have hm1 : Dafny.IMap.Mem (interpretPrivate st).extra (view - 1) :=
        (h1.1 (view - 1)).1
    obtain ⟨hm1', hloc1, hat⟩ :=
      viewProof_localization pcall0 crypto cparams codec st id evt qy
      (view - 1) vp h1 h2
    have hvv : view - 1 + 1 = view := by unfold View at *; omega
    simp
      only [unsealAtView, hv0, ↓reduceIte, MultiviewImplementation.unsealImpl,
      MultiviewImplementation.unsealImplNonzero,
        MultiviewImplementation.unsealImplHelper]
    have hm1n : ¬ ¬ Dafny.IMap.Mem (interpretPrivate st).extra (view - 1) :=
        not_not.mpr hm1
    simp only [hm1n, ↓reduceDIte]
    obtain ⟨hk, hqv⟩ :=
        rn_queryValid_at pcall0 crypto cparams codec st id evt qy h2 (view - 1)
    obtain ⟨-, -, -, -, hmono, -, -⟩ := hqv
    have eg : Dafny.IMap.get (interpretPrivate st).extra (view - 1) hm1 =
        Dafny.IMap.get st.extra (view - 1) hm1' := rfl
    have hpt : ∀ c, checkPrepareCertificateForViewProof pcall0 codec
        (interpretPrivate st) view c = AbstractView.privateCertificateValue
          (pcall0 (JoinProgram.codecAt codec (view - 1))).pcertx
          (checkEarlierPrepareCertificateProxy pcall0 codec st.extra (view - 1))
          (Dafny.IMap.get st.extra (view - 1) hm1').priv (view - 1) c := by
      intro c
      rw [rn_check_for_viewProof_eq,
          privateCertificateValue_proxy_at pcall0 codec st.extra
            (view-1) c hm1',
        hvv]
    have hext := viewProofCheck_extensional _
      (Dafny.IMap.get st.extra (view - 1) hm1').priv _ _ vp hmono hpt
    simp only [eg, hext]
    have hsel : ∀ c : ValueCertificate,
        (if c.view = view - 1 then
          (pcall0 (JoinProgram.codecAt codec (view - 1))).pcertx
            (Dafny.IMap.get st.extra (view - 1) hm1').priv c
        else checkPrepareCertificateForViewProof pcall0 codec
              (interpretPrivate st) view c) =
        AbstractView.privateCertificateValue
          (pcall0 (JoinProgram.codecAt codec (view - 1))).pcertx
          (checkEarlierPrepareCertificateProxy pcall0 codec st.extra (view - 1))
          (Dafny.IMap.get st.extra (view - 1) hm1').priv (view - 1) c := by
      intro c
      split_ifs with hc
      · simp [AbstractView.privateCertificateValue,
            AbstractView.privateCertificateValueHelper, hc]
      · rw [hpt]
    simp only [hsel]
    have hat' := hat hloc1
    revert hat'
    generalize AbstractView.privateCertificateValue
          (pcall0 (JoinProgram.codecAt codec (view - 1))).pcertx
          (checkEarlierPrepareCertificateProxy pcall0 codec st.extra (view - 1))
          (Dafny.IMap.get st.extra (view - 1) hm1').priv (view - 1) = A
    generalize (pcall0 (JoinProgram.codecAt codec (view - 1))).vcertx
      (Dafny.IMap.get st.extra (view - 1) hm1').priv A vp = pc
    generalize (qy.fn (view - 1)).checkReceivedNewViewMessage
        (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy
            (view - 1 + 1)) vp () = r
    intro ⟨e1, e2⟩
    rcases pc with _ | _ | c
    · have : r = none := by simpa using e1
      subst this; simp [MultiviewImplementation.unsealHelper2]
    · have hr : r.isSome = true := by simpa using e1
      have := (e2 rfl).1 rfl
      rcases r with _ | _ | ⟨v, c'⟩
      · simp at hr
      · simp [MultiviewImplementation.unsealHelper2]
      · simp at this
    · obtain ⟨-, f2⟩ := e2 rfl
      obtain ⟨g1, g2, g3⟩ := f2 rfl
      rcases r with _ | _ | ⟨v, c'⟩
      · simp at e1
      · simp at g1
      · simp only [Option.get!_some] at g2 g3
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at g3
        subst g2
        simp [MultiviewImplementation.unsealHelper2, ← g3]

theorem rn_commit_value {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option MultiviewAPI.Parameters))
    (codec : Codec.Bytes (View × M)) (st : State P) (id : NodeID)
    (qy : Query) (msg : Runtime.Message) (sigs : List Signature)
    (h1 : Invar' pcall0 codec st)
    (hq : ProofBuilder.TreeOverNatQueryValid (@AbstractView.spec P M Nonce)
        crypto codec pcall0 st id (.message msg sigs) qy)
    (h5 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (u : MultiviewAPI.UnsealQ) (mview : View) (vmsg : M)
    (hdec : codec.dec msg = some (mview, vmsg))
    (hmv : Dafny.IMap.Mem st.extra mview)
    (hc : ((interpretPrivateCall pcall0 codec).commit u (interpretPrivate st) id
      msg sigs).isSome = true) :
    ((interpretPrivateCall pcall0 codec).commit u (interpretPrivate st) id
      msg sigs).get! = ((pcall0 (JoinProgram.codecAt codec mview)).commit
        (ViewAPI.checkViewProof (MultiviewImplementation.unsealImpl qy mview u))
        (Dafny.IMap.get st.extra mview hmv).priv id msg sigs).get!.2 := by
  have hpo :
      PrivateCommitOk pcall0 codec u (interpretPrivate st) id msg sigs := by
    by_contra hn
    simp [interpretPrivateCall, privateCommit, privateCommitHelper, hn] at hc
  have hmv' : Dafny.IMap.Mem (interpretPrivate st).extra mview := hmv
  have heq : (interpretPrivateCall pcall0 codec).commit u
      (interpretPrivate st) id msg sigs =
      some ((pcall0 (JoinProgram.codecAt codec mview)).commit
        (checkViewProofForCommit pcall0 codec mview u (interpretPrivate st))
        (Dafny.IMap.get st.extra mview hmv).priv id msg sigs).get!.2 := by
    simp only [interpretPrivateCall, privateCommit, privateCommitHelper, hpo,
      ↓reduceIte, hdec, hmv', ↓reduceDIte]
    rfl
  rw [heq, Option.get!_some]
  have hun := establish_unsealEquivalence u qy pcall0 crypto cparams codec st id
    (.message msg sigs) h1 hq h5 msg sigs rfl mview vmsg hdec
  simp only at hun
  have hp :
      (AbstractMultiview.proxy u (interpretPrivateCall pcall0 codec) crypto
      (ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0)
          interpretNode st)
      (interpretNode codec st id st.nodes[id]!.get!)).extra.priv =
        interpretPrivate st :=
    rn_interpretExtra_priv pcall0 codec st
  rw [hp] at hun
  have hpe :=
    privateCall_commit_checkViewProofEquivalence pcall0 qy crypto codec
    cparams st id msg sigs
    (ViewAPI.checkViewProof (MultiviewImplementation.unsealImpl qy mview u))
    (checkViewProofForCommit pcall0 codec mview u (interpretPrivate st))
      mview h1 ?_ hmv hq
  · rw [hpe]
  · intro vp
    have e := hun vp
    unfold checkViewProofForCommit ViewAPI.checkViewProof
        RuntimeLibrary.futureOptionBool
    rw [e]
    split_ifs with h0
    · subst h0
      simp only [MultiviewImplementation.unsealImpl, ↓reduceIte,
        MultiviewImplementation.unsealImplZero]
      generalize u vp () = r
      rcases r with _ | _ | v <;> simp
    · simp

theorem rn_next_local_msg_ccert {M P Nonce : Type} (args : NextArgs M P Nonce)
    (id : NodeID) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : QueryValidity args) (h3 : Invar' args.pcall0 args.codec (next args))
    (ctx : MultiviewAPI.Context)
    (created : Time) (src : NodeID) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce))
    (hloc : args.tr.base = .local_ id ctx (.message created src msg presigs))
    (h5 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (mview : View) (vmsg : M) (hdec : args.codec.dec msg = some (mview, vmsg))
    (hp : PartialInvar args.pcall0 args.codec args.st) (hg : RnAGate args ctx) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    (interpretNode args.codec (next args) id
      (next args).nodes[id]!.get!).ccert = (AbstractMultiview.nextNode
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto
        args.codec ast atr id (interpretNode args.codec args.st id
            args.st.nodes[id]!.get!)).ccert := by
  intro ast atr
  obtain ⟨qy, hqy⟩ := rn_query_some args h2 id ctx _ hloc h5
  obtain ⟨hlen, hget⟩ := rn_nextNodes_get args id ctx _ hloc h5 qy hqy id
  simp only [↓reduceIte] at hget
  have hsome' : (next args).nodes[id]!.isSome = true := by rw [hget]; rfl
  have hid' : id < (next args).nodes.length := hlen ▸ h5.1
  have hvs := h1.1
  have hvs' := h3.1
  have hm0' : Dafny.IMap.Mem (next args).nodes[id]!.get! 0 :=
      (hvs' 0).2.1 id ⟨hid', hsome'⟩
  have hm0 : Dafny.IMap.Mem args.st.nodes[id]!.get! 0 := (hvs 0).2.1 id h5
  rw [rn_interpretNode_ccert _ _ _ _ hm0']
  have hanode :
      (interpretNode args.codec args.st id args.st.nodes[id]!.get!).ccert =
      rnCertRead args.st.nodes[id]!.get! (anyDormantView args.st.nodes) :=
    rn_interpretNode_ccert _ _ _ _ hm0
  have hevt : EnumeratedNetwork.transitionEvent args.crypto args.tr.base =
      .message msg (EnumeratedNetwork.signMessages args.crypto presigs src) := by
    rw [hloc]; rfl
  have hq : ProofBuilder.TreeOverNatQueryValid (@AbstractView.spec P M Nonce)
      args.crypto args.codec args.pcall0 args.st id
      (.message msg (EnumeratedNetwork.signMessages args.crypto presigs src)) qy := by
    have := h2.2.1
    unfold QueryValidityHelper at this
    rw [hqy, hloc] at this
    exact this
  have hpi : PartialInvar args.pcall0 args.codec args.st := hp
  have hpi' : PartialInvar args.pcall0 args.codec (next args) :=
    partialInvar_next_local args h1 h2 h3 id ctx _ hloc hp hg.1 hg.2
  have hview : ∀ v, ∃ hx : Dafny.IMap.Mem args.st.extra v,
      Dafny.IMap.Mem args.st.nodes[id]!.get! v ∧
        Dafny.IMap.Mem (next args).nodes[id]!.get! v ∧
      ((next args).nodes[id]!.get! v).get! =
        nextNodeView args (Dafny.IMap.get args.st.extra v hx) ctx qy
          args.st.nodes[id]!.get! v := by
    intro v
    have hx := (hvs v).1
    have hmv := (hvs v).2.1 id h5
    obtain ⟨-, hmv', hnv⟩ :=
        rn_nextNode_at args v hx id ctx _ hloc h5 qy hqy hmv
    exact ⟨hx, hmv, hmv', hnv⟩
  have hbase : ∀ v,
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy v).base =
      if v = mview then .local_ id (rnKctx qy ctx v)
                         (.message created src msg presigs)
      else if v = mview + 1 then .local_ id (rnKctx qy ctx v) .interrupt
      else .global .noop := by
    intro v
    rw [rn_transitionV_base, hloc, hqy,
        rn_baseV_message _ _ _ qy id ctx created src msg presigs mview
      vmsg hdec]
  have hkeep : ∀ v, v ≠ mview → ((next args).nodes[id]!.get! v).get!.ccert =
        (args.st.nodes[id]!.get! v).get!.ccert := by
    intro v hv
    obtain ⟨hx, hmv, -, hnv⟩ := hview v
    rw [hnv]
    apply rn_nextNodeView_ccert_keep args ctx qy _ _ v hmv
    right
    intro d c cr s m p
    rw [hbase v, ite_eq_right hv]
    split_ifs <;> simp
  have hbd : ∀ v, Dafny.IMap.Mem args.st.nodes[id]!.get! v →
      (args.st.nodes[id]!.get! v).get!.ccert.isSome = true →
        v < anyDormantView args.st.nodes := by
    intro v hm hc
    exact rn_started_below_bound _ h1.2.1 id h5 v hm
      (committed_node_has_viewProof args.pcall0 args.codec args.st id v h1 hpi.1
          h5.1 h5.2 hm hc)
  have hbd' : ∀ v, Dafny.IMap.Mem (next args).nodes[id]!.get! v →
      ((next args).nodes[id]!.get! v).get!.ccert.isSome = true →
      v < anyDormantView (next args).nodes := by
    intro v hm hc
    exact rn_started_below_bound _ h3.2.1 id ⟨hid', hsome'⟩ v hm
      (committed_node_has_viewProof args.pcall0 args.codec (next args) id v h3
        hpi'.1 hid' hsome' hm hc)
  have hmt : ∀ v w, Dafny.IMap.Mem args.st.nodes[id]!.get! v →
      Dafny.IMap.Mem args.st.nodes[id]!.get! w →
      (args.st.nodes[id]!.get! v).get!.ccert.isSome = true →
      (args.st.nodes[id]!.get! w).get!.ccert.isSome = true →
      (args.st.nodes[id]!.get! v).get!.ccert.get! =
        (args.st.nodes[id]!.get! w).get!.ccert.get! :=
    fun v w a b c d => node_commits_match args.pcall0 args.codec args.st id v w
      h1 hpi h5.1 h5.2 a b c d
  have hmt' : ∀ v w, Dafny.IMap.Mem (next args).nodes[id]!.get! v →
      Dafny.IMap.Mem (next args).nodes[id]!.get! w →
      ((next args).nodes[id]!.get! v).get!.ccert.isSome = true →
      ((next args).nodes[id]!.get! w).get!.ccert.isSome = true →
      ((next args).nodes[id]!.get! v).get!.ccert.get! =
        ((next args).nodes[id]!.get! w).get!.ccert.get! :=
    fun v w a b c d => node_commits_match args.pcall0 args.codec (next args) id
      v w h3 hpi' hid' hsome' a b c d
  have hmm : Dafny.IMap.Mem args.st.extra mview := (hvs mview).1
  have hcodec : ∀ m s, (Runtime.Event.message msg
      (EnumeratedNetwork.signMessages args.crypto presigs src) :
      Event) = .message m s →
      (args.codec.dec m).isSome =
        ((JoinProgram.codecAt args.codec mview).dec m).isSome := by
    intro m s e
    injection e with e1 e2
    subst e1
    simp [JoinProgram.codecAt, JoinProgram.decoderAt, hdec]
  have hmatch :=
    match_commitReceiveTransitionOk ctx.unseal_ qy args.pcall0 args.crypto
    args.cparams args.codec args.st id _ h1 hq h5 msg
      (EnumeratedNetwork.signMessages args.crypto presigs src)
    rfl mview vmsg hdec hmm hpi
  simp only at hmatch
  rw [mv_commit_receive_codec args.codec (JoinProgram.codecAt args.codec mview)
    _ _ _ _ _ hcodec] at hmatch
  have hbm := hbase mview
  rw [ite_eq_left rfl] at hbm
  rcases ha : rnCertRead args.st.nodes[id]!.get!
      (anyDormantView args.st.nodes) with _ | val
  ·
    have hnone : ∀ v, Dafny.IMap.Mem args.st.nodes[id]!.get! v →
        (args.st.nodes[id]!.get! v).get!.ccert.isSome = false := by
      intro v hm
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      rw [rnCertRead_some _ _ hbd hmt v hm hc] at ha
      cases ha
    have hanone : (interpretNode args.codec args.st id
        args.st.nodes[id]!.get!).ccert.isNone = true := by rw [hanode, ha]; rfl
    obtain ⟨hx, hmv, hmv', hnv⟩ := hview mview
    by_cases hcr : AbstractMultiview.CommitReceiveTransitionOk args.codec
        (interpretPrivateCall args.pcall0 args.codec)
        (AbstractMultiview.proxy ctx.unseal_
          (interpretPrivateCall args.pcall0 args.codec) args.crypto ast
            (interpretNode args.codec args.st id args.st.nodes[id]!.get!)) id
        (.message msg (EnumeratedNetwork.signMessages args.crypto presigs src))
          ctx.unseal_
    · have hvc := hmatch.2 ⟨hcr, hanone⟩
      have hcm :=
        rn_nextNodeView_commit args ctx qy _ _ mview id created src msg
        presigs hbm hvc
      rw [← hnv] at hcm
      have hcs :
          ((next args).nodes[id]!.get! mview).get!.ccert.isSome = true := by
        rw [hcm]; rfl
      rw [rnCertRead_some _ _ hbd' hmt' mview hmv' hcs, hcm]
      rw [rn_absNode_ccert_commit args id ctx created src msg presigs
        hloc _ hcr hanone]
      have hpc :
          ((interpretPrivateCall args.pcall0 args.codec).commit ctx.unseal_
          (interpretPrivate args.st) id msg
            (EnumeratedNetwork.signMessages args.crypto presigs src)).isSome =
          true := by
        have := hcr
        simp only [AbstractMultiview.CommitReceiveTransitionOk] at this
        have e : ast.extra.priv = interpretPrivate args.st :=
            rn_interpretExtra_priv args.pcall0 args.codec args.st
        simp only [AbstractMultiview.proxy_old] at this
        rw [e] at this
        exact this.2.2.2.1
      have hast : ast.extra.priv = interpretPrivate args.st :=
          rn_interpretExtra_priv args.pcall0 args.codec args.st
      rw [hast, rn_commit_value args.pcall0 args.crypto args.cparams args.codec
            args.st id qy msg _ h1
        hq h5 ctx.unseal_ mview vmsg hdec hmm hpc]
      rfl
    · have hvc : ¬ _ := fun h => hcr (hmatch.1 h)
      have hkm :=
        rn_nextNodeView_no_commit args ctx qy _ _ mview id created src msg
        presigs hbm hmv hvc
      rw [← hnv] at hkm
      rw [rnCertRead_none]
      · have hnc : id ≠ id ∨
            ¬ AbstractMultiview.CommitReceiveTransitionOk args.codec
            (interpretPrivateCall args.pcall0 args.codec)
            (AbstractMultiview.proxy ctx.unseal_
              (interpretPrivateCall args.pcall0 args.codec) args.crypto ast
                (interpretNode args.codec args.st id args.st.nodes[id]!.get!))
                id
            (EnumeratedNetwork.transitionEvent args.crypto
                (.local_ id ctx (.message created src msg presigs)))
            ctx.unseal_ ∨
              (interpretNode args.codec args.st id
                args.st.nodes[id]!.get!).ccert.isSome =
            true := Or.inr (Or.inl hcr)
        rw [rn_absNode_ccert args id id ctx _ hloc _ hnc, hanode, ha]
      · intro v hm
        by_cases hv : v = mview
        · subst hv; rw [hkm]; exact hnone v ((hview v).2.1)
        · rw [hkeep v hv]; exact hnone v ((hview v).2.1)
  ·
    have hcv : Dafny.IMap.Mem args.st.nodes[id]!.get!
          (pickFirstNodeCertView args.st.nodes[id]!.get! 0
              (anyDormantView args.st.nodes)) ∧
        (args.st.nodes[id]!.get!
          (pickFirstNodeCertView args.st.nodes[id]!.get! 0
          (anyDormantView args.st.nodes))).get!.ccert.isSome = true ∧
        val = (args.st.nodes[id]!.get!
          (pickFirstNodeCertView args.st.nodes[id]!.get! 0
          (anyDormantView args.st.nodes))).get!.ccert.get! := by
      unfold rnCertRead at ha
      simp only at ha
      split_ifs at ha with hh
      · exact ⟨hh.1, hh.2, (Option.some.inj ha).symm⟩
    generalize pickFirstNodeCertView args.st.nodes[id]!.get! 0
      (anyDormantView args.st.nodes) = w at hcv
    obtain ⟨hmw, hcw, hval⟩ := hcv
    have hkw : ((next args).nodes[id]!.get! w).get!.ccert =
        (args.st.nodes[id]!.get! w).get!.ccert := by
      by_cases hw : w = mview
      · subst hw
        obtain ⟨hx, hmv, -, hnv⟩ := hview w
        rw [hnv]
        exact rn_nextNodeView_ccert_keep args ctx qy _ _ w hmv (Or.inl hcw)
      · exact hkeep w hw
    have hmw' : Dafny.IMap.Mem (next args).nodes[id]!.get! w := (hview w).2.2.1
    have hcw' : ((next args).nodes[id]!.get! w).get!.ccert.isSome = true :=
        hkw ▸ hcw
    rw [rnCertRead_some _ _ hbd' hmt' w hmw' hcw', hkw, ← hval]
    have hasome : (interpretNode args.codec args.st id
        args.st.nodes[id]!.get!).ccert.isSome = true := by rw [hanode, ha]; rfl
    rw [rn_absNode_ccert args id id ctx _ hloc _ (Or.inr (Or.inr hasome)),
      hanode, ha]

theorem reachable_node_next_local {M P Nonce : Type} (args : NextArgs M P Nonce)
    (id : NodeID) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : QueryValidity args) (h3 : Invar' args.pcall0 args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h5 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (hp : PartialInvar args.pcall0 args.codec args.st)
    (hg : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true →
      RnAGate args ctx) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args

    interpretNode args.codec st' id st'.nodes[id]!.get! =
      AbstractMultiview.nextNode ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec ast atr id
        (interpretNode args.codec args.st id args.st.nodes[id]!.get!) := by
  intro ast atr st'
  have hext : ∀ a b : AbstractMultiview.Node, a.start = b.start →
      a.time = b.time → a.vproof = b.vproof → a.ccert = b.ccert → a = b := by
    intro a b e1 e2 e3 e4; cases a; cases b; simp_all
  have hcc : (interpretNode args.codec (next args) id
      (next args).nodes[id]!.get!).ccert =
      (AbstractMultiview.nextNode
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto
        args.codec ast atr id
          (interpretNode args.codec args.st id
            args.st.nodes[id]!.get!)).ccert := by
    by_cases hm : ∃ (created : Time) (src : NodeID)
        (msg : Runtime.Message) (presigs : List (Runtime.Message × Nonce))
          (mview : View) (vmsg : M),
        l = .message created src msg presigs ∧
          args.codec.dec msg = some (mview, vmsg) ∧ id = dest
    · obtain ⟨created, src, msg, presigs, mview, vmsg, hl, hdec, hid⟩ := hm
      subst hl hid
      exact rn_next_local_msg_ccert args id h1 h2 h3 ctx created src msg presigs
        hloc h5 mview vmsg hdec hp (hg h5)
    · apply reachable_node_next_local_no_cert args id h1 h2 h3
          dest ctx l hloc h5 ?_ hp hg
      by_cases hid : id = dest
      · right
        subst hid
        revert hloc hm
        cases l with
        | message created src msg presigs =>
          intro hloc hm
          simp only
          rcases hd : args.codec.dec msg with _ | ⟨mview, vmsg⟩
          · rfl
          · exact absurd ⟨created, src, msg, presigs, mview, vmsg, rfl, hd, rfl⟩
                hm
        | _ => intro _ _; trivial
      · left; exact hid
  have hm0 : Dafny.IMap.Mem args.st.nodes[id]!.get! 0 := (h1.1 0).2.1 id h5
  obtain ⟨b1, b2, b3⟩ := rn_interpretNode_fields args.codec args.st id _ hm0
  by_cases hid : id = dest
  · subst hid
    obtain ⟨e1, e2, e3⟩ := rn_destNode_fields args h1 h2 id ctx l hloc h5
    unfold AbstractMultiview.nextNode
    simp only [atr, hloc, ↓reduceIte]
    exact hext _ _ e1 e2 e3 (by
      have := hcc
      unfold AbstractMultiview.nextNode at this
      simp only [atr, hloc, ↓reduceIte] at this
      exact this)
  ·
    have hsame : (next args).nodes[id]! = args.st.nodes[id]! := by
      by_cases hdv : dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      · obtain ⟨qy, hqy⟩ := rn_query_some args h2 dest ctx l hloc hdv
        obtain ⟨-, hg⟩ := rn_nextNodes_get args dest ctx l hloc hdv qy hqy id
        rw [hg, ite_eq_right hid]
      · rw [(rn_next_local_nodes_none args dest ctx l hloc (Or.inr hdv)).1]
    have hm0' :
        Dafny.IMap.Mem (next args).nodes[id]!.get! 0 := by rw [hsame]; exact hm0
    obtain ⟨a1, a2, a3⟩ :=
        rn_interpretNode_fields args.codec (next args) id _ hm0'
    have habs : ∀ f : AbstractMultiview.Node → Prop,
        f (interpretNode args.codec args.st id args.st.nodes[id]!.get!) →
        f (AbstractMultiview.nextNode
          ((interpretPrivateCall args.pcall0) args.codec)
          args.crypto args.codec ast atr id
            (interpretNode args.codec args.st id args.st.nodes[id]!.get!)) := by
      intro f hf
      unfold AbstractMultiview.nextNode
      simp only [atr, hloc, hid, ↓reduceIte]
      exact hf
    apply hext _ _ ?_ ?_ ?_ hcc
    · rw [a1, hsame]
      exact habs (fun n => (args.st.nodes[id]!.get! 0).get!.start = n.start)
        b1.symm
    · rw [a2, hsame]
      exact habs (fun n => (args.st.nodes[id]!.get! 0).get!.time = n.time)
        b2.symm
    · rw [a3, hsame]
      exact habs
        (fun n => Option.map (·.1) (args.st.nodes[id]!.get! 0).get!.vproof =
        n.vproof) b3.symm

end MultiviewRestriction
