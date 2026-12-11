import Lib4.EphemeralLog.Transition
import Framework.Linkaux.OkFrom

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralLogRestriction

theorem entry_fair_unfold {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (task : AbstractEphemeralBroadcast.Task)
    (h : Dafny.IMap.Mem st.extra key) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let codeck := JoinProgram.codecAt codec key
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).Fair crypto codec pcall0)
      (key, task) st rtr
    ↔ AbstractEphemeralBroadcast.FairHelper (pcall0 codeck) crypto codeck task
        (entrySt st key h)
          (entryTr pcall0 cparams crypto codec st tr qy key) := by
  intro rtr codeck
  simp only [simVertex, ProofBuilder.treeOverNatVertex,
    ProofBuilder.TreeOverNatVertexFair,
    AbstractEphemeralBroadcast.spec, AbstractEphemeralBroadcast.Fair]
  exact ⟨fun hf => hf h, fun hf _ => hf⟩

theorem entry_valid_local_from_log {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (hint : EntriesIntact st)
    (h2 : Dafny.IMap.Mem st.extra theEntry) (h3 : ProofBuilder.QueryValidity
      crypto codec
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h4 : let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
           interpretNode st
      match tr.base with
      | .local_ dest ctx _ =>
        dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome
        →
        ¬ ctx.checkTimedOut ()
      | .global _ => True) :
    let stk := entrySt st theEntry h2
    let trk := entryTr pcall0 cparams crypto codec st tr qy theEntry
    match trk.base with
    | .local_ dest ctx _ =>
      dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome
      →
      ¬ ctx.checkTimedOut () ∧
      ¬ ctx.retire () ∧
      ¬ stk.nodes[dest]!.get!.retired
    | .global _ => True := by
  intro stk trk
  rcases hkb : trk.base with g | ⟨kdest, kctx, kl⟩
  · trivial
  · dsimp only
    rintro ⟨hkl, hks⟩
    obtain ⟨ctx, l, htb, -, -⟩ :=
      entryTr_local_shape pcall0 cparams crypto codec st tr qy theEntry
      kdest kctx kl hkb
    have hlen : stk.nodes.length = st.nodes.length :=
        (ProofBuilder.nodesOverNat_spec _ _).symm
    have hin : EntriesInNodes st.nodes := h1.2.1
    have hsome : ∀ i : Nat, stk.nodes[i]!.isSome = st.nodes[i]!.isSome :=
      nodesOverNat_is_some st.nodes theEntry hin
    have hdl : kdest < st.nodes.length := hlen ▸ hkl
    have hds : st.nodes[kdest]!.isSome := (hsome kdest) ▸ hks
    have hq : qy.isSome := by
      have := h3.1
      rw [htb] at this
      exact this.1 ⟨hdl, hds⟩
    have hctx :=
      entry_step_context_aux pcall0 cparams crypto codec st tr qy theEntry
      (by rw [htb]; exact ⟨hdl, hds⟩) hq
    simp only at hctx
    rw [hkb, htb] at hctx
    obtain ⟨hu, hc, hr⟩ := hctx
    have hnr : ¬ stk.nodes[kdest]!.get!.retired :=
      ((AbstractEphemeralBroadcast.noneRetiredNodes_iff _).1
        (entry_intact_at_aux st theEntry h1 hint).2) kdest ⟨hkl, hks⟩
    have hsi := semiInterpretNodes_at codec st kdest hdl hds
    have h4' := h4
    simp only [htb, ProofBuilder.semiInterpretStateExtra] at h4'
    have hto := h4' ⟨hsi.1, by rw [hsi.2]; rfl⟩
    rw [hc]
    exact ⟨hto, hr, hnr⟩

theorem stepStable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (st.stable → st'.stable) ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ id : NodeID, id < st.nodes.length →
      st'.nodes[id]!.isSome = st.nodes[id]!.isSome) := by
  intro st'
  obtain ⟨hlen, hsome⟩ := simNext_nodes pcall0 cparams crypto codec st tr qy
  refine ⟨?_, hlen, fun id hid => (hsome id hid).1⟩
  intro hs
  simp only [st', simNext, ProofBuilder.next]
  split_ifs
  · exact hs
  · split
    · split <;> simp [hs]
    · exact hs

theorem transition_task_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters))
    (atask : AbstractEphemeralLog.Task) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx := ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec vx.ctx0 EphemeralLogImplementation.context
        (Invar pcall0) Orders.NatNat
      interpretExtra interpretNode (interpretTransition pcall0 cparams) measure_
      (vx.extra' crypto codec pcall0) (vx.node' crypto codec pcall0) vx.Tickp
        (vx.Qyp crypto codec pcall0)
      (vx.Fair crypto codec pcall0)
        (AbstractEphemeralLog.Fair (interpretPrivateCall pcall0 codec) crypto
          codec)
      AbstractEphemeralLog.HonestContextStep atask st tr qy := by
  intro spec cparams vx h
  obtain ⟨⟨hinv, hpc, hint⟩, hqv, hcs⟩ := h
  have hlcx := logContextStep_of_honest codec st tr _ hcs
  dsimp only
  generalize hS : (ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
    (vx.node' crypto codec pcall0) st
    { base := ProofBuilder.restrictTransition EphemeralLogImplementation.context
        crypto codec vx.ctx0 qy tr.base, abs := tr.abs }) = st'
  have hS' :
      st' = simNext pcall0 cparams crypto codec st tr qy := by rw [← hS]; rfl
  have hlen : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := ProofBuilder.semiInterpretNodes_spec _ _ _
  by_cases hA : AboutToCommit atask st
  swap
  ·
    left
    show AbstractEphemeralLog.FairHelper (interpretPrivateCall pcall0 codec)
      crypto codec atask
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) _
    rw [AbstractEphemeralLog.fairHelper_old]
    split_ifs with hd
    · dsimp only
      intro hH
      obtain ⟨hcc, -, hs1, hs2, -, hdl, hps, hstab⟩ := hH
      exfalso
      apply hA
      have hd' : atask.dest < st.nodes.length ∧
          st.nodes[atask.dest]!.isSome := by
        have := hd
        simp only [ProofBuilder.semiInterpretStateExtra] at this
        rw [hlen, semi_interpret_is_some] at this
        exact this
      have hno : nodeOf st atask.dest =
          some (interpretNodeAt st.nodes[atask.dest]!.get!) := by
        simp only [nodeOf, hd', and_self, ↓reduceIte]
      have hat := (semiInterpretNodes_at codec st atask.dest hd'.1 hd'.2).2
      have hcc' :
          (interpretNodeAt st.nodes[atask.dest]!.get!).ccert.isNone := by
        have := hcc
        simp only [ProofBuilder.semiInterpretStateExtra] at this
        rw [hat] at this
        exact this
      simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
        decide_eq_true_eq] at hs1 hs2 hdl hps hstab
      exact
          ⟨hstab, by rw [hno]; rfl, by rw [hno]; exact hcc', hs1, hs2, hdl, hps⟩
    · trivial
  have hMe : measure_ codec atask st =
      ((1, 0), ProofBuilder.AbstractTask.extraF
          (theEntry, { dest := atask.dest })) := by
    simp only [measure_, hA.1, hA, not_true_eq_false, ↓reduceIte]
  have hstab' : st'.stable = true := by
    rw [hS']; exact (stepStable pcall0 cparams crypto codec st tr qy).1 hA.1
  rw [hMe]
  by_cases hF : ProofBuilder.Fair vx.Tickp (vx.Fair crypto codec pcall0)
    (ProofBuilder.AbstractTask.extraF (theEntry, { dest := atask.dest })) st
    { base := ProofBuilder.restrictTransition EphemeralLogImplementation.context
        crypto codec vx.ctx0 qy tr.base, abs := tr.abs }
  swap
  · right
    by_cases hA' : AboutToCommit atask st'
    · right
      have hMe' : measure_ codec atask st' =
          ((1, 0), ProofBuilder.AbstractTask.extraF
              (theEntry, { dest := atask.dest })) := by
        simp only [measure_, hstab', hA', not_true_eq_false, ↓reduceIte]
      rw [hMe']
      exact ⟨hF, rfl, rfl⟩
    · left
      have hMe' : measure_ codec atask st' =
          ((0, 0), ProofBuilder.AbstractTask.tickF) := by
        simp only [measure_, hstab', hA', not_true_eq_false, ↓reduceIte]
      rw [hMe']
      simp [Orders.NatNat, Orders.NatNatLess]
  left
  have hEF := (entry_fair_unfold pcall0 cparams crypto codec st tr qy theEntry
    { dest := atask.dest } (hinv.1 theEntry)).1 hF
  obtain ⟨hstab0, hno, hcc0, hs1, hs2, hdl, hps⟩ := hA
  have hd' : atask.dest < st.nodes.length ∧ st.nodes[atask.dest]!.isSome := by
    by_contra hc
    simp only [nodeOf, hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
        at hno
  obtain ⟨node, hnode⟩ := Option.isSome_iff_exists.1 hd'.2
  have hin : EntriesInNodes st.nodes := hinv.2.1
  have hmn : Dafny.IMap.Mem node theEntry := by
    have := hin atask.dest theEntry hd'; rwa [hnode] at this
  have hnd : st.nodes[atask.dest]!.get! = node := by rw [hnode]; rfl
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (hinv.1 theEntry)
  show AbstractEphemeralLog.FairHelper (interpretPrivateCall pcall0 codec)
    crypto codec atask
    (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st)
      _
  rw [AbstractEphemeralLog.fairHelper_old]
  dsimp only
  have hdast : atask.dest <
      (ProofBuilder.semiInterpretNodes interpretNode codec st).length ∧
      (ProofBuilder.semiInterpretNodes interpretNode codec
          st)[atask.dest]!.isSome := by
    rw [hlen, semi_interpret_is_some]; exact hd'
  simp only [ProofBuilder.semiInterpretStateExtra, hdast, and_self, ↓reduceIte]
  intro hH
  obtain ⟨-, hvl, -⟩ := hH
  have hVL :=
    entry_valid_local_from_log pcall0 cparams crypto codec st tr qy hinv hint
    (hinv.1 theEntry) hqv hvl
  dsimp only at hVL
  have hstkn : (entrySt st theEntry (hinv.1 theEntry)).nodes =
      ProofBuilder.nodesOverNat st.nodes theEntry := rfl
  have hstke : (entrySt st theEntry (hinv.1 theEntry)).extra = e0 := by
    have := Dafny.IMap.get_eq st.extra theEntry (hinv.1 theEntry)
    rw [he0] at this
    exact (Option.some.inj this).symm
  obtain ⟨hkl, hkat⟩ := nodesOverNat_at st.nodes theEntry atask.dest hd'.1 hd'.2
      (by rw [hnd]; exact hmn)
  rw [hnd] at hkat
  rw [AbstractEphemeralBroadcast.fairHelper_old] at hEF
  dsimp only at hEF
  rw [hstkn, hstke] at hEF
  simp only [hkl, hkat, Option.isSome_some, and_self, ↓reduceIte,
      Option.get!_some] at hEF
  rw [hstkn] at hVL
  have hnodeof : nodeOf st atask.dest = some (interpretNodeAt node) := by
    simp only [nodeOf, hd', and_self, ↓reduceIte, hnd]
  have hccn : (node theEntry).get!.ccert.isNone := by
    rw [hnodeof] at hcc0
    simp only [Option.get!_some] at hcc0
    have := interpret_ccert_is_some node hmn
    revert hcc0 this
    cases (interpretNodeAt node).ccert <;> cases (node theEntry).get!.ccert <;>
        simp
  have hes : entrySend st.extra = e0.send := by simp only [entrySend, he0]
  have hed :
      entryDeadline st.extra = e0.deadline := by simp only [entryDeadline, he0]
  have hep :
      e0.pstable = true := by have := hps; simp only [EntryStable, he0]
                               at this; exact this
  have hnr : ¬ (node theEntry).get!.retired := by
    have := hint atask.dest theEntry ⟨hd'.1, hd'.2, by rw [hnd]; exact hmn⟩
    rwa [hnd] at this
  have hP := hEF ⟨hkl, hccn, hnr, hes ▸ hs1, hes ▸ hs2, hed ▸ hdl, hep, hstab0,
    decide_eq_true hVL⟩
  rcases hkb : (entryTr pcall0 cparams crypto codec st tr qy theEntry).base with
    g | ⟨kdest, kctx, kl⟩
  · rw [hkb] at hP; exact hP.elim
  rw [hkb] at hP
  obtain ⟨hklm, hkd, hcr⟩ := hP
  simp only at hkd
  subst hkd
  have hsh := entry_step_shape_aux pcall0 cparams crypto codec st tr qy theEntry
    (by simp only; rw [hkb]; cases kl <;> simp_all)
  have hsc :=
      entry_step_context_aux pcall0 cparams crypto codec st tr qy theEntry
  simp only at hsh hsc
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · rw [htb] at hsh; exact hsh.elim
  rw [htb] at hsh hsc
  cases l with
  | message created src msg presigs =>
    rw [hkb] at hsh
    obtain ⟨⟨hdd, hkl'⟩, hev, hdec, hdecv⟩ := hsh
    subst hdd hkl'
    have hqs : qy.isSome := by
      have := hqv.1; rw [htb] at this; exact this.1 hd'
    have hctxe := hsc hd' hqs
    rw [hkb] at hctxe
    obtain ⟨hu, -⟩ := hctxe
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hqs
    subst hq
    refine ⟨trivial, rfl, ?_⟩
    simp only [EnumeratedNetwork.transitionEvent] at hcr ⊢
    obtain ⟨-, -, hph, hphv, -, -⟩ := hcr
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hdec
    rw [hv] at hdecv
    simp only at hdecv
    cases hphase : (pcall0 (JoinProgram.codecAt codec theEntry)).phase
        (EphemeralBroadcastAPI.checkViewProof kctx.unseal_)
          e0.priv atask.dest msg
        (EnumeratedNetwork.signMessages crypto presigs src) with
    | noop => rw [hphase] at hph; exact hph.elim
    | commit cert val =>
      have hres : (interpretPrivateCall pcall0 codec).commit ctx.unseal_
          (interpretPrivate st)
          atask.dest msg (EnumeratedNetwork.signMessages crypto presigs src) =
            some (theEntry, cert, val) := by
        show interpretCommit pcall0 codec _ _ _ _ _ = _
        rw [interpretCommit_at pcall0 codec st ctx.unseal_
          atask.dest msg _ v hv e0 (by rw [hdecv]; exact he0)]
        rw [hdecv, ← hu, hphase]
      have hlc : logCommit pcall0 crypto codec st tr =
          some (theEntry, cert, val) := by
        simp only [logCommit, htb, EnumeratedNetwork.transitionEvent]
        exact hres
      have hl := hlcx
      unfold LogContextStep at hl
      rw [htb] at hl
      obtain ⟨-, hve, -⟩ := hl hd'
      have hECS :=
        entry_commit_step_at pcall0 crypto codec aparams st tr (some q)
        atask.dest node
        theEntry (honestQuery_some st tr q) hint hinv (by rw [htb])
          ⟨hd'.1, hnode⟩ rfl
        (by simp only; have := hqv.2 q rfl; rw [htb] at this ⊢; exact this)
      simp only at hECS
      obtain ⟨-, -, -, -, hiff, hval⟩ := hECS
      rw [hlc] at hiff hval
      have hfresh := hiff.2 ⟨rfl, rfl⟩
      have hv2 := hval hfresh
      rw [he0] at hv2
      obtain ⟨-, -, hv3⟩ := hv2
      simp only [Option.get!_some] at hv3
      simp only [AbstractEphemeralLog.CommitReceiveTransitionOk,
        interpretExtra, hres, hes,
        hes ▸ hs1, Option.isSome_some, Option.get!_some, ↓reduceIte, true_and]
      exact hv3
  | _ => exact hsh.elim

theorem child_context_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (hint : EntriesIntact st)
    (h3 : ProofBuilder.QueryValidity crypto codec
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (hlc : LogContextStep codec st tr) (key : SeqNum)
    (h : Dafny.IMap.Mem st.extra key) :
    AbstractEphemeralBroadcast.HonestContextStep (entrySt st key h)
      (entryTr pcall0 cparams crypto codec st tr qy key) := by
  unfold AbstractEphemeralBroadcast.HonestContextStep
    AbstractEphemeralBroadcast.ContextStep
  rcases hkb : (entryTr pcall0 cparams crypto codec st tr qy key).base with
    g | ⟨kdest, kctx, kl⟩
  · trivial
  rintro ⟨_, hn⟩
  have hlen : (entrySt st key h).nodes.length = st.nodes.length :=
    (ProofBuilder.nodesOverNat_spec _ _).symm
  obtain ⟨hkl, hks, -⟩ := honestNode_iff_get!.1 hn
  have hd : kdest < st.nodes.length ∧ st.nodes[kdest]!.isSome :=
    ⟨hlen ▸ hkl, (nodesOverNat_is_some st.nodes key h1.2.1 kdest) ▸ hks⟩
  obtain ⟨ctx, l, htb, -, -⟩ :=
    entryTr_local_shape pcall0 cparams crypto codec st tr qy key kdest kctx kl
      hkb
  have hq : qy.isSome := by
    have := h3.1; rw [htb] at this; exact this.1 hd
  obtain ⟨ctx', l', htb', hu, -⟩ :=
    entryTr_unseal pcall0 cparams crypto codec st tr qy key kdest kctx kl hkb hd
      (by rw [htb]; exact hq)
  rw [htb] at htb'
  simp only [EnumeratedNetwork.Transition.local_.injEq] at htb'
  obtain ⟨-, rfl, -⟩ := htb'
  have hl := hlc
  unfold LogContextStep at hl
  rw [htb] at hl
  obtain ⟨-, hX, -⟩ := hl hd
  obtain ⟨hve, hvn⟩ := entry_contextStep_at_u codec st key ctx.unseal_ h1 hX
  have he := Dafny.IMap.get_eq st.extra key h
  rw [he] at hve
  dsimp only
  rw [hu]
  refine ⟨hve, hvn, fun node hn' => ?_⟩
  obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn'
  exact (entryIntactStep_local _ _
    (entryIntactStep_of pcall0 cparams crypto codec st tr qy key h1 hint
      (honestQuery_of_validity pcall0 cparams crypto codec st tr qy h3) _ he)
    kdest kctx kl hkb ⟨hkl, hks⟩).2.2.2

theorem traversal {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) :
    Traverses pcall0 crypto codec aparams :=
  ⟨Orders.natNat_spec, side_query_relation,
    side_queryContextCompatible (P := P) (Nonce := Nonce) pcall0
      crypto codec aparams,
    side_queryEquivalencePreserved (P := P) (Nonce := Nonce) pcall0
      crypto codec aparams,
    side_contextEquivalencePreserved (P := P) (Nonce := Nonce) pcall0
      crypto codec aparams,
    side_queryValidCompatible (P := P) pcall0 crypto codec,
    fun st => state_condition_at pcall0 crypto codec aparams st,
    fun st id evt qy => query_condition_at pcall0 crypto codec
      aparams st id evt qy,
    fun st tr qy => transition_condition_at pcall0 crypto codec
      aparams st tr qy,
    fun st tr qy id => transition_node_condition_at pcall0 crypto codec
      aparams st tr qy id,
    fun atask st tr qy => transition_task_condition_at pcall0 crypto codec
      aparams atask st tr qy,
    fun st tr qy ⟨⟨hI1, _, hint⟩, hqv, hcs⟩ key h =>
      child_context_step pcall0 (ProofBuilder.mapParams Function_.identity
        aparams) crypto codec st tr qy hI1 hint hqv
        (logContextStep_of_honest codec st tr _ hcs) key h⟩

theorem proof_ok {M P Nonce : Type} [DecidableEq M] :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params _
  exact ⟨param_refinement params, traversal pcall crypto codec params⟩

theorem proof_from {M P Nonce : Type} [DecidableEq M] :
    ProofBuilderImplementation.EdgeFrom ProofBuilder.Params.UI
      (fun dir => ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir)
          EphemeralLogImplementation.pp)
      (proof (M := M) (P := P) (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ _ => trivial, fun _ _ h =>
      EphemeralLogImplementation.pp_ui h⟩

end EphemeralLogRestriction
