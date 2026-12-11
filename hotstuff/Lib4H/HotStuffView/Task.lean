import Lib4H.HotStuffView.Extra
import Lib4H.HSViewChangeVote.Relay

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffViewRestriction

noncomputable def Fair {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (ctx0 : Context) (ctask : Task)
    (st : State P1 P2)
    (rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2)) :
    Prop :=
  AbstractProtocol2Sum.Fair codec ctx0
    ((AbstractHotStuffRound.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)).Fair crypto (AbstractProtocol2Sum.codec1 codec)
      pcall0.first)
    ((AbstractHSViewChangeVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)).Fair crypto (AbstractProtocol2Sum.codec2 codec)
      pcall0.second) ctask st rtr

noncomputable def restrictedTransition {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2) :=
  { base := ProofBuilder.restrictTransition HotStuffViewImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base,
    abs := args.tr.abs }

theorem task_ast_honest {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2) (i : Nat)
    (node : AbstractHotStuffView.Node) :
    HonestNode (ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st).nodes i node ↔
    ∃ n, st.nodes[i]! = some n ∧ i < st.nodes.length ∧
      node = interpretNodeHelper n := by
  have hl : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  rw [honestNode_iff_get!]
  simp only [ProofBuilder.semiInterpretStateExtra, hl,
    semiInterpretNodes_getElem!]
  constructor
  · rintro ⟨hi, hs, rfl⟩
    cases hn : st.nodes[i]! with
    | none => rw [hn] at hs; simp at hs
    | some n => exact ⟨n, rfl, hi, rfl⟩
  · rintro ⟨n, hn, hi, rfl⟩
    exact ⟨hi, by rw [hn]; rfl, by rw [hn]; rfl⟩

theorem task_restrict_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (q : Query)
    (hq : args.qy = some q) :
    (restrictedTransition args).base = .local_ dest
      (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
        ctx) l := by
  simp only [restrictedTransition, ProofBuilder.restrictTransition, hb, hq]

theorem task_restrict_none {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : ¬ (dest < args.st.nodes.length ∧
      args.st.nodes[dest]!.isSome = true))
    (h2 : QueryValidity args) :
    (restrictedTransition args).base = .local_ dest args.ctx0 l := by
  have hqn : args.qy = none := by
    have := h2.1; rw [hb] at this
    cases hq : args.qy with
    | none => rfl
    | some q => rw [hq] at this; exact absurd (this.mpr rfl) hv
  simp only [restrictedTransition, ProofBuilder.restrictTransition, hb, hqn]

theorem task_t1_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (q : Query)
    (hq : args.qy = some q)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (c0 : Context) :
    AbstractProtocol2Sum.transition1 args.codec c0 args.st
        (restrictedTransition args) =
      { base := AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest
          (HotStuffViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ dest ctx l)) q ctx) l),
        abs := args.tr.abs.first } := by
  simp only [AbstractProtocol2Sum.transition1,
    task_restrict_local args dest ctx l hb q hq,
    AbstractProtocol2Sum.wrapTransition, hv, and_self, ↓reduceIte]
  rfl

theorem task_t2_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (q : Query)
    (hq : args.qy = some q)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (c0 : Context) :
    AbstractProtocol2Sum.transition2 args.codec c0 args.st
        (restrictedTransition args) =
      { base := AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest
          (HotStuffViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ dest ctx l)) q ctx) l),
        abs := args.tr.abs.second } := by
  simp only [AbstractProtocol2Sum.transition2,
    task_restrict_local args dest ctx l hb q hq,
    AbstractProtocol2Sum.wrapTransition, hv, and_self, ↓reduceIte]
  rfl

theorem task_t1_none {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : ¬ (dest < args.st.nodes.length ∧
      args.st.nodes[dest]!.isSome = true))
    (h2 : QueryValidity args) (c0 : Context) :
    AbstractProtocol2Sum.transition1 args.codec c0 args.st
        (restrictedTransition args) =
      { base := AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest c0 l),
        abs := args.tr.abs.first } := by
  simp only [AbstractProtocol2Sum.transition1,
    task_restrict_none args dest ctx l hb hv h2,
    AbstractProtocol2Sum.wrapTransition, hv, ↓reduceIte]
  rfl

theorem task_t2_none {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : ¬ (dest < args.st.nodes.length ∧
      args.st.nodes[dest]!.isSome = true))
    (h2 : QueryValidity args) (c0 : Context) :
    AbstractProtocol2Sum.transition2 args.codec c0 args.st
        (restrictedTransition args) =
      { base := AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest c0 l),
        abs := args.tr.abs.second } := by
  simp only [AbstractProtocol2Sum.transition2,
    task_restrict_none args dest ctx l hb hv h2,
    AbstractProtocol2Sum.wrapTransition, hv, ↓reduceIte]
  rfl

theorem task_live_at {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hlive : AbstractHotStuffView.LiveStep
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy })
    (hLMV : CommitLeftMayVote args) :
    ((args.st.nodes[dest]!.get!.first.ccert.isSome = true ∧
        ctx.left () = true) ∨
      (¬ ctx.left () = true ∧
        ctx.failures () ≤ args.st.extra.first.params.view)) ∧
    (args.st.extra.first.send.isSome = true ∧
      args.st.extra.first.send.get!.2.isSome = true ∧
      args.st.nodes[dest]!.get!.first.pvote.isNone = true ∧
      args.st.nodes[dest]!.get!.first.pccert.isNone = true ∧
      args.st.nodes[dest]!.get!.first.ccert.isNone = true →
        ctx.mayVote args.st.extra.first.send.get!.2.get! = true) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  simp only [AbstractHotStuffView.LiveStep, hb] at hlive
  have h := hlive (interpretNodeHelper n)
    ((task_ast_honest args.codec args.st dest _).2 ⟨n, hn, hv.1, rfl⟩)
  have e_node : (ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st).nodes[dest]!.get! =
        interpretNodeHelper n := by
    simp only [ProofBuilder.semiInterpretStateExtra,
      semiInterpretNodes_getElem!, hn, Option.map_some, Option.get!_some]
  unfold CommitLeftMayVote at hLMV
  rw [hb] at hLMV
  simp only [AbstractHotStuffView.proxy_old] at hLMV
  rw [e_node] at hLMV
  have hm := h.elim (fun h' => hLMV h'.1 h'.2) (fun h' => h'.2.2)
  rw [hn, Option.get!_some]
  refine ⟨?_, fun ⟨hs1, hs2, hpv, hpc, hcc⟩ => hm ⟨hs1, hs2, ?_, ?_, ?_⟩⟩
  · rcases h with ⟨hc, hl⟩ | ⟨hl, hf, -⟩
    · left; exact ⟨by simpa [interpretNodeHelper] using hc, hl⟩
    · right; exact ⟨hl, hf⟩
  · simp_all [interpretNodeHelper]
  · simp_all [interpretNodeHelper]
  · simp_all [interpretNodeHelper]

def StepNoCommit {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  match args.tr.base with
  | .local_ dest _ _ =>
    dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true →
      args.st.nodes[dest]!.get!.first.ccert.isNone = true
  | .global _ => True

theorem task_stepNoCommit {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h : AbstractHotStuffView.NoHonestCommit
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st).nodes) : StepNoCommit args := by
  unfold StepNoCommit
  split
  · rename_i dest _ _ _
    intro hv
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
    have hc := h dest (interpretNodeHelper n)
      ((task_ast_honest args.codec args.st dest _).2 ⟨n, hn, hv.1, rfl⟩)
    rw [hn, Option.get!_some]
    simpa [interpretNodeHelper] using hc
  · trivial

theorem task_round_validLocal {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args)
    (hlive : AbstractHotStuffView.LiveStep
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy })
    (hnovc : ∀ id, id < args.st.nodes.length ∧
      args.st.nodes[id]!.isSome = true →
        args.st.nodes[id]!.get!.second.send.isNone = true)
    (hLMV : CommitLeftMayVote args) (c0 : Context) :
    let st1 := AbstractProtocol2Sum.state1 args.st
    match (AbstractProtocol2Sum.transition1 args.codec c0 args.st
        (restrictedTransition args)).base with
    | .local_ dest ctx _ =>
      dest < st1.nodes.length ∧ st1.nodes[dest]!.isSome = true →
        AbstractHotStuffRound.ValidContextExtra st1.extra ctx.unseal_ ∧
        AbstractHotStuffRound.ValidContextNodes st1.nodes ctx.unseal_ ∧
        AbstractHotStuffRound.StopOk st1.nodes[dest]!.get! ctx ∧
        AbstractHotStuffRound.MayVoteSend st1.extra st1.nodes[dest]!.get! ctx ∧
        ¬ ctx.retire () = true ∧ ¬ st1.nodes[dest]!.get!.retired = true
    | .global _ => True := by
  intro st1
  have hl1 := AbstractProtocol2Sum.nodes1_spec args.st.nodes
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp [AbstractProtocol2Sum.transition1, restrictedTransition,
      ProofBuilder.restrictTransition, hb, AbstractProtocol2Sum.wrapTransition,
      AbstractProtocol2Sum.lockstep1]
  by_cases hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨q, hq, -, hV⟩ := queryValidity_local args dest ctx l hb hv h2
    rw [task_t1_local args dest ctx l hb q hq hv c0]
    obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
      (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l))
          q ctx) l
    rw [e1]
    intro _
    obtain ⟨hevce, hebvc, -, -⟩ :=
      context_ok_persists args h1 h2 hctx dest ctx l hb hv
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
    have hn1 : st1.nodes[dest]! = some n.first := by
      simp only [st1, AbstractProtocol2Sum.state1, nodes1_getElem!, hn,
        Option.map_some]
    obtain ⟨hlft, hmay⟩ := task_live_at args dest ctx l hb hv hlive hLMV
    rw [hn, Option.get!_some] at hlft hmay
    have hto : q.second.checkTimedOut () = false := by
      have := ((forall_honestNode_iff_get! _ _ _).1 hV.2.1 (by
        simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
          Option.map_some, ← AbstractProtocol2Sum.nodes2_spec]
        exact ⟨hv.1, rfl⟩)).2.2.2.1
      simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
        Option.map_some, Option.get!_some] at this
      rw [this]
      have := hnovc dest hv
      rw [hn] at this
      simpa using this
    have hret : ¬ n.first.retired = true := by
      have := (nodesInvar_cvote args.st h1.2.2.2.2.1 dest hv).1
      rwa [hn] at this
    refine ⟨hevce, (ebValidContext_iff args.st.nodes ctx.unseal_).mpr hebvc,
      ?_, ?_, ?_, ?_⟩
    · rw [hn1, Option.get!_some]
      unfold AbstractHotStuffRound.StopOk
      rcases hlft with ⟨hc, -⟩ | ⟨hlft, -⟩
      · right; exact hc
      · left; simp [HotStuffViewImplementation.context, hto, hlft]
    · rw [hn1, Option.get!_some]
      exact fun hs => hmay hs
    · simp [HotStuffViewImplementation.context, RuntimeLibrary.futureFalse]
    · rw [hn1]; exact hret
  · rw [task_t1_none args dest ctx l hb hv h2 c0]
    obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest c0 l
    rw [e1]
    intro hv'
    exfalso; apply hv
    obtain ⟨hv1, hv2⟩ := hv'
    refine ⟨by simpa [st1, AbstractProtocol2Sum.state1] using hv1, ?_⟩
    simp only [st1, AbstractProtocol2Sum.state1, nodes1_getElem!,
      Option.isSome_map] at hv2
    exact hv2

theorem task_vc_liveStep {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hlive : AbstractHotStuffView.LiveStep
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy })
    (hLMV : CommitLeftMayVote args) (hSNC : StepNoCommit args) (c0 : Context) :
    AbstractHSViewChangeVote.LiveStep (AbstractProtocol2Sum.state2 args.st)
      (AbstractProtocol2Sum.transition2 args.codec c0 args.st
        (restrictedTransition args)) := by
  have hl2 := AbstractProtocol2Sum.nodes2_spec args.st.nodes
  unfold AbstractHSViewChangeVote.LiveStep
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp [AbstractProtocol2Sum.transition2, restrictedTransition,
      ProofBuilder.restrictTransition, hb, AbstractProtocol2Sum.wrapTransition,
      AbstractProtocol2Sum.lockstep2]
  by_cases hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    rw [task_t2_local args dest ctx l hb q hq hv c0]
    obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest
      (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l))
          q ctx) l
    rw [e2]
    intro _ _
    obtain ⟨hlft, -⟩ := task_live_at args dest ctx l hb hv hlive hLMV
    have hnc : args.st.nodes[dest]!.get!.first.ccert.isNone = true := by
      unfold StepNoCommit at hSNC; rw [hb] at hSNC; exact hSNC hv
    have hnl : ¬ ctx.left () = true := by
      rcases hlft with ⟨hc, -⟩ | ⟨h, -⟩
      · rw [Option.isNone_iff_eq_none.mp hnc] at hc; simp at hc
      · exact h
    have hf : ctx.failures () ≤ args.st.extra.first.params.view := by
      rcases hlft with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h hnl
      · exact h
    have hlft := hnl
    refine ⟨by simpa [HotStuffViewImplementation.context,
      HotStuffViewImplementation.viewChangeContext] using hlft, ?_⟩
    have hvw : args.st.extra.first.params.view =
        args.st.extra.second.params.view := h1.2.1
    simp only [HotStuffViewImplementation.context,
      HotStuffViewImplementation.viewChangeContext,
      AbstractProtocol2Sum.state2]
    rw [← hvw]; exact hf
  · rw [task_t2_none args dest ctx l hb hv h2 c0]
    obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest c0 l
    rw [e2]
    intro node hn
    exfalso; apply hv
    obtain ⟨hv1, hv2⟩ := honestNode_iff_guard.1 ⟨node, hn⟩
    refine ⟨by simpa [AbstractProtocol2Sum.state2] using hv1, ?_⟩
    simp only [AbstractProtocol2Sum.state2, nodes2_getElem!,
      Option.isSome_map] at hv2
    exact hv2

theorem task_commit_fair_transfer {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (tdest : NodeID)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args) (hLMV : CommitLeftMayVote args)
    (hF : Fair args.pcall0 args.crypto args.codec args.ctx0
      (.first { dest := tdest }) args.st (restrictedTransition args)) :
    AbstractHotStuffView.Fair ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec (.commitF tdest)
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy } := by
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length = args.st.nodes.length := by
    simp [ProofBuilder.semiInterpretNodes]
  have hl1 := AbstractProtocol2Sum.nodes1_spec args.st.nodes
  rw [AbstractHotStuffView.Fair, AbstractHotStuffView.fairHelper_old]
  dsimp only
  rintro ⟨htd, hts, hcc, hs1, hs2, hcom, hcst, hstab, hlive⟩
  simp only [ProofBuilder.semiInterpretStateExtra, hl,
    semiInterpretNodes_getElem!, Option.isSome_map] at htd hts hcc hstab
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hts
  have hn' : args.st.nodes[tdest]!.get! = n := by rw [hn]; rfl
  rw [hn] at hcc
  simp only [Option.map_some, Option.get!_some, interpretNodeHelper] at hcc
  simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
    decide_eq_true_eq] at hcom
  have hab : AboutToCommit args.st := by
    rcases hcom with hd | ha
    · have := hd tdest ⟨htd, hts⟩
      rw [hn', Option.isNone_iff_eq_none.mp hcc] at this
      simp at this
    · exact ha
  obtain ⟨hps, hsend, hsend2, hdl, -, hnovc⟩ := hab
  have hnr : ¬ n.first.retired = true := by
    have := (nodesInvar_cvote args.st h1.2.2.2.2.1 tdest ⟨htd, hts⟩).1
    rwa [hn'] at this
  have hok : args.st.extra.first.ctxok = true := h1.2.2.2.2.2.2.2.1.1
  have hvl := task_round_validLocal args h1 h2 hctx hlive hnovc hLMV args.ctx0
  simp only [Fair, AbstractProtocol2Sum.Fair, AbstractHotStuffRound.spec,
    ProofBuilder.Vertex.build, AbstractHotStuffRound.Fair,
    AbstractHotStuffRound.fairHelper_old] at hF
  have htd1 : tdest < (AbstractProtocol2Sum.state1 args.st).nodes.length ∧
      (AbstractProtocol2Sum.state1 args.st).nodes[tdest]!.isSome = true := by
    simp only [AbstractProtocol2Sum.state1, ← hl1, nodes1_getElem!, hn,
      Option.map_some, Option.isSome_some]
    exact ⟨htd, trivial⟩
  have hnode1 : (AbstractProtocol2Sum.state1 args.st).nodes[tdest]!.get! =
      n.first := by
    simp only [AbstractProtocol2Sum.state1, nodes1_getElem!, hn,
      Option.map_some, Option.get!_some]
  simp only [htd1, and_self, ↓reduceIte, hnode1] at hF
  unfold AbstractHotStuffRound.FairProxy at hF
  have hF' := hF ⟨htd1.1, hcc, hnr, hsend, hsend2, hdl, hps, hok, hstab,
    decide_eq_true hvl⟩
  clear hF
  cases hb : args.tr.base with
  | global g =>
    simp only [hb, AbstractProtocol2Sum.transition1, restrictedTransition,
      ProofBuilder.restrictTransition, AbstractProtocol2Sum.wrapTransition,
      AbstractProtocol2Sum.lockstep1] at hF'
  | local_ dest ctx l =>
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    swap
    · exfalso
      rw [task_t1_none args dest ctx l hb hv h2 args.ctx0] at hF'
      obtain ⟨l', e⟩ := lockstep1_local args.codec dest args.ctx0 l
      simp only [e] at hF'
      obtain ⟨-, rfl, -⟩ := hF'
      exact hv ⟨htd, hts⟩
    obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h2
    rw [task_t1_local args dest ctx l hb q hq hv args.ctx0] at hF'
    have hq3 := h2.2 q hq
    rw [hb] at hq3
    have hcor := commit_receive_transition_correspondence args.pcall0
      args.crypto args.codec args.cparams args.st dest
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
      ctx.unseal_ h1 hv hq3
    simp only at hcor
    cases l with
    | interrupt => simp [AbstractProtocol2Sum.lockstep1] at hF'
    | timeout t => simp [AbstractProtocol2Sum.lockstep1] at hF'
    | message cr src msg ps =>
      simp only [AbstractProtocol2Sum.lockstep1] at hF'
      cases hd : args.codec.dec msg with
      | none => simp [hd] at hF'
      | some u =>
        cases u with
        | second v => simp [hd] at hF'
        | first b =>
          simp only [hd] at hF'
          obtain ⟨-, rfl, hcr⟩ := hF'
          refine ⟨rfl, ?_⟩
          simp only [ProofBuilder.semiInterpretStateExtra,
            semiInterpretNodes_getElem!, hn, Option.map_some,
            Option.get!_some]
          rw [hn'] at hcor
          refine hcor.mpr ?_
          have e1 : AbstractHotStuffRound.computeCommitSend
              (AbstractProtocol2Sum.state1 args.st).nodes =
              computeCommitSend args.st.nodes :=
            (commit_send_bridge_invar args.st h1.2.2.2.2.1).2.1
          have e2 : (AbstractProtocol2Sum.state1 args.st).nodes.length =
              args.st.nodes.length := by
            simp [AbstractProtocol2Sum.state1]
          rw [e1, e2] at hcr
          exact hcr

theorem reachable_task_commit {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (tdest : NodeID)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (_h3 : Invar args.crypto args.codec (next args))
    (hctx : ContextStepArgs args) (hLMV : CommitLeftMayVote args) :
    let (amu, ctask) := measure_ args.codec (.commitF tdest) args.st
    let (amu', ctask') := measure_ args.codec (.commitF tdest) (next args)
    AbstractHotStuffView.Fair ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec (.commitF tdest)
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy } ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.crypto args.codec args.ctx0) ctask
        args.st (restrictedTransition args) ∧
      amu = amu' ∧ ctask = ctask') := by
  simp only [measure_]
  by_cases hF : Fair args.pcall0 args.crypto args.codec args.ctx0
      (.first { dest := tdest }) args.st (restrictedTransition args)
  · exact Or.inl (task_commit_fair_transfer args tdest h1 h2 hctx hLMV hF)
  · exact Or.inr (Or.inr ⟨hF, trivial, trivial⟩)

theorem task_sent_sub_honest (nodes : List (Option Node)) :
    Partition.sub_ (nodesViewChangeSent nodes)
      (AbstractHotStuffView.seqHonest nodes) = true := by
  rw [Partition.sub_iff]
  refine
      ⟨by simp [nodesViewChangeSent, AbstractHotStuffView.seqHonest,
           EnumeratedNetwork.honestNodes], fun i h h' hi => ?_⟩
  simp only [nodesViewChangeSent, AbstractHotStuffView.seqHonest,
    EnumeratedNetwork.honestNodes, Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true, List.getElem_map] at hi ⊢
  exact hi.1

theorem task_all_honest_voted_is_majority (nodes : List (Option Node))
    (dest : NodeID) (h1 : dest < nodes.length ∧ nodes[dest]!.isSome = true)
    (h2 : SeqUtil.find (Partition.compl_ (nodesViewChangeSent nodes)
      (AbstractHotStuffView.seqHonest nodes))
      = nodes.length) : MajorityViewChangeSent nodes := by
  have hsub := task_sent_sub_honest nodes
  have hlc := (Partition.compl_spec _ _).1 hsub
  have hlh : (AbstractHotStuffView.seqHonest nodes).length = nodes.length := by
    simp [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes]
  have hnone : Partition.count (Partition.compl_ (nodesViewChangeSent nodes)
      (AbstractHotStuffView.seqHonest nodes)) = 0 := by
    rw [← Partition.count_none, Partition.noneN_eq]
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hf : i < SeqUtil.find (Partition.compl_ (nodesViewChangeSent nodes)
          (AbstractHotStuffView.seqHonest nodes)) := by
            rw [h2]; rw [hlc, hlh] at hi; exact hi
      simp only [List.getElem_replicate]
      exact SeqUtil.find_at _ i hf
  have hneg := (Partition.negate _ _ hsub).2
  rw [hnone] at hneg
  have hpos : Partition.count (AbstractHotStuffView.seqHonest nodes) > 0 := by
    rw [Partition.count1]
    refine ⟨dest, by rw [hlh]; exact h1.1, ?_⟩
    simp only [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes,
      List.getElem_map]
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
      (AbstractHotStuffView.seqHonest args.st.nodes))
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
  have hsl : (AbstractHotStuffView.seqHonest args.st.nodes).length =
      args.st.nodes.length := by
    simp [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes]
  have hfl :=
    (SeqUtil.find_spec (Partition.compl_ (nodesViewChangeSent args.st.nodes)
    (AbstractHotStuffView.seqHonest args.st.nodes))).1
  rw [hcl, hsl] at hfl
  have hidl : idf < args.st.nodes.length := by
    rcases Nat.lt_or_ge idf args.st.nodes.length with h | h
    · exact h
    · exact absurd (task_all_honest_voted_is_majority args.st.nodes tdest hd
        (by simp only [idf] at h hfl ⊢; omega)) hm
  have hfv :=
    (SeqUtil.find_spec (Partition.compl_ (nodesViewChangeSent args.st.nodes)
    (AbstractHotStuffView.seqHonest args.st.nodes))).2
      (by rw [hcl, hsl]; exact hidl)
  rw [← getElem!_pos] at hfv
  replace hfv : (Partition.compl_ (nodesViewChangeSent args.st.nodes)
    (AbstractHotStuffView.seqHonest args.st.nodes))[idf]! = true := hfv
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
      (AbstractHotStuffView.seqHonest args.st.nodes) = true := by
    rw [← hh]; exact task_sent_sub_honest _
  have hle := Partition.find_compl_mono _ _ _ hsub' hsub hsub2
  have hcl2 := (Partition.compl_spec _ _).1 hsub2
  have hfl2 :=
    (SeqUtil.find_spec (Partition.compl_ (nodesViewChangeSent (next args).nodes)
    (AbstractHotStuffView.seqHonest args.st.nodes))).1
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
          (AbstractHotStuffView.seqHonest args.st.nodes)) ≠ idf := by
        intro heq
        have hv := (SeqUtil.find_spec
          (Partition.compl_ (nodesViewChangeSent (next args).nodes)
          (AbstractHotStuffView.seqHonest args.st.nodes))).2
            (by rw [hcl2, hsl, heq]; exact hidl)
        rw [← getElem!_pos] at hv
        rw [heq, Partition.compl_eq hsub2, getElem!_pos _ idf
          (by simp [nodesViewChangeSent, hlen, hsl]; omega),
            List.getElem_zipWith,
          ← getElem!_pos, ← getElem!_pos, task_nvs_getElem!, hm'] at hv
        simp [hms] at hv
      generalize SeqUtil.find
        (Partition.compl_ (nodesViewChangeSent (next args).nodes)
        (AbstractHotStuffView.seqHonest args.st.nodes)) = b at hle hne hfl2 ⊢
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
        (AbstractHotStuffView.seqHonest args.st.nodes)) = b at hle hfl2 ⊢
      simp only [idf] at hle hidl ⊢
      generalize SeqUtil.find
        (Partition.compl_ (nodesViewChangeSent args.st.nodes)
        (AbstractHotStuffView.seqHonest args.st.nodes)) = a at hle hidl ⊢
      by_cases hab : a = b
      · subst hab; exact Or.inr rfl
      · left
        have : a < b := lt_of_le_of_ne hle hab
        split_ifs <;> omega

theorem task_majorityViewChangeSent_nodes2 (nodes : List (Option Node)) :
    MajorityViewChangeSent nodes ↔ AbstractHSViewChangeVote.MajoritySent
        (AbstractProtocol2Sum.nodes2 nodes) := by
  unfold MajorityViewChangeSent AbstractHSViewChangeVote.MajoritySent
  rw [seqHonest_nodes2, nodesViewChangeSent_nodes2]

theorem task_nvrecv_or_commit {Private Message Nonce : Type}
    (pcall : AbstractHotStuffView.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffView.StateProxy Private)
    (tr : AbstractHotStuffView.Transition Private Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context) (cr : Time)
    (src : NodeID) (msg : Runtime.Message) (ps : List (Runtime.Message × Nonce))
    (hb : tr.base = .local_ dest ctx (.message cr src msg ps))
    (h : (AbstractHotStuffView.nextNodeLocal pcall crypto codec st tr).nvrecv =
      true)
    (hn : ¬ st.node.nvrecv = true) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    AbstractHotStuffView.NewViewReceiveTransitionOk codec pcall st dest evt
        ctx.unseal_ ctx.checkEntry ctx.checkEarlierCertificate ∨
      AbstractHotStuffView.CommitReceiveTransitionOk codec pcall st dest evt
        ctx.unseal_ := by
  intro evt
  by_cases hc : AbstractHotStuffView.CommitReceiveTransitionOk codec pcall st
    dest evt ctx.unseal_
  · exact Or.inr hc
  left
  by_contra hnv
  apply hn
  revert h
  simp only [AbstractHotStuffView.nextNodeLocal, hb]
  simp only [evt, hb] at hc hnv
  simp only [hc, hnv, ↓reduceIte, true_and, Bool.or_false, decide_false]
  split_ifs <;> simp

theorem vc_nextNodeLocal_recv_of {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHSViewChangeVote.StateProxy Private)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce) (dest : NodeID)
    (ctx : HSViewChangeVoteAPI.Context) (cr : Time) (src : NodeID)
    (msg : Runtime.Message) (ps : List (Runtime.Message × Nonce))
    (hb : tr.base = .local_ dest ctx (.message cr src msg ps))
    (h : AbstractHSViewChangeVote.MessageReceiveOk vv codec st.size
      st.xz.msent st.extra.priv st.node st.snode dest
      (EnumeratedNetwork.transitionEvent crypto tr.base)
      ctx.checkPrepareCertificate ctx.checkViewProof) :
    (AbstractHSViewChangeVote.nextNodeLocal vv crypto codec st tr).recv =
      true := by
  rw [hb] at h
  simp only [AbstractHSViewChangeVote.nextNodeLocal,
    AbstractHSViewChangeVote.InterruptWakeOk,
    AbstractHSViewChangeVote.TimeoutOk, hb]
  simp only [EnumeratedNetwork.transitionEvent,
    AbstractHSViewChangeVote.MessageReceiveOk] at h ⊢
  obtain ⟨hd, hv, hs, hm, hok, hr, hn⟩ := h
  simp only [false_and, ↓reduceIte, hd, hv, hs, hok.1, hok,
    and_self, Bool.or_eq_true, decide_eq_true_eq]
  simp [hm, hr, hn]

theorem task_receive_fair_transfer {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (tdest : NodeID)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args) (hLMV : CommitLeftMayVote args)
    (hmaj : MajorityViewChangeSent args.st.nodes)
    (hF : Fair args.pcall0 args.crypto args.codec args.ctx0
      (.second (.receiveF tdest)) args.st (restrictedTransition args)) :
    AbstractHotStuffView.Fair ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec (.terminateF tdest)
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy } := by
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length = args.st.nodes.length := by
    simp [ProofBuilder.semiInterpretNodes]
  have hl2 := AbstractProtocol2Sum.nodes2_spec args.st.nodes
  rw [AbstractHotStuffView.Fair, AbstractHotStuffView.fairHelper_old]
  dsimp only
  rintro ⟨htd, hts, hnr, -, -, hnhc, hstab, hlive⟩
  have hSNC := task_stepNoCommit args hnhc
  simp only [ProofBuilder.semiInterpretStateExtra, hl,
    semiInterpretNodes_getElem!, Option.isSome_map] at htd hts hnr hstab
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hts
  have hn' : args.st.nodes[tdest]!.get! = n := by rw [hn]; rfl
  rw [hn] at hnr
  simp only [Option.map_some, Option.get!_some, interpretNodeHelper] at hnr
  simp only [Fair, AbstractProtocol2Sum.Fair, AbstractHSViewChangeVote.spec,
    ProofBuilder.Vertex.build, AbstractHSViewChangeVote.Fair] at hF
  replace hF := AbstractHSViewChangeVote.fairHelper_receiveF_apply hF
  have hpre :
      tdest < (AbstractProtocol2Sum.state2 args.st).nodes.length ∧
      (AbstractProtocol2Sum.state2 args.st).nodes[tdest]!.isSome = true ∧
      ¬ (AbstractProtocol2Sum.state2 args.st).nodes[tdest]!.get!.recv =
        true ∧
      AbstractHSViewChangeVote.MajoritySent
        (AbstractProtocol2Sum.state2 args.st).nodes ∧
      (AbstractProtocol2Sum.state2 args.st).stable = true ∧
      AbstractHSViewChangeVote.LiveStep (AbstractProtocol2Sum.state2 args.st)
        (AbstractProtocol2Sum.transition2 args.codec args.ctx0 args.st
          (restrictedTransition args)) := by
    simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn, ← hl2,
      Option.map_some, Option.isSome_some, Option.get!_some]
    exact ⟨htd, trivial, hnr, (task_majorityViewChangeSent_nodes2 _).mp hmaj,
        hstab, task_vc_liveStep args h1 h2 hlive hLMV hSNC args.ctx0⟩
  dsimp only at hF
  cases hb : args.tr.base with
  | global g =>
    simp only [hb, AbstractProtocol2Sum.transition2, restrictedTransition,
      ProofBuilder.restrictTransition, AbstractProtocol2Sum.wrapTransition,
      AbstractProtocol2Sum.lockstep2] at hF hpre
    exact hF hpre
  | local_ dest ctx l =>
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    swap
    · exfalso
      rw [task_t2_none args dest ctx l hb hv h2 args.ctx0] at hF hpre
      obtain ⟨l', e⟩ := lockstep2_local args.codec dest args.ctx0 l
      simp only [e] at hF hpre
      obtain ⟨-, rfl, -⟩ := hF hpre
      exact hv ⟨htd, hts⟩
    obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    rw [task_t2_local args dest ctx l hb q hq hv args.ctx0] at hF hpre
    obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest
      (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l))
          q ctx) l
    rw [e2] at hF hpre
    simp only at hF
    obtain ⟨hmsg, rfl, -, -, hmro⟩ := hF hpre
    cases l with
    | interrupt =>
      simp only [AbstractProtocol2Sum.lockstep2,
        EnumeratedNetwork.Transition.local_.injEq, true_and] at e2
      subst e2; exact hmsg.elim
    | timeout t =>
      simp only [AbstractProtocol2Sum.lockstep2,
        EnumeratedNetwork.Transition.local_.injEq, true_and] at e2
      subst e2; exact hmsg.elim
    | message cr src msg ps =>
    refine ⟨rfl, ?_⟩
    simp only [ProofBuilder.semiInterpretStateExtra,
      semiInterpretNodes_getElem!, hn, Option.map_some, Option.get!_some]
    have hrecv : (stepNode args dest ctx).second.recv = true := by
      have hT2 : transition2 args.crypto args.codec args.tr args.ctx0
          args.qy =
            { base := .local_ dest
                (HotStuffViewImplementation.context args.codec
                  (EnumeratedNetwork.transitionEvent args.crypto
                    (.local_ dest ctx (.message cr src msg ps))) q
                    ctx).second l2,
              abs := args.tr.abs.second } := by
        rw [← e2]
        simp only [transition2, hb, hq]
      simp only [stepNode]
      rw [hT2, proxy2_eq_proxy args.crypto _ args.st
        ⟨.local_ dest _ l2, args.tr.abs.second⟩ _, hn']
      have e : (AbstractProtocol2Sum.state2 args.st).nodes[dest]!.get! =
          n.second := by
        simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
          Option.map_some, Option.get!_some]
      rw [e] at hmro
      cases l2 with
      | interrupt => exact hmsg.elim
      | timeout t => exact hmsg.elim
      | message cr2 src2 msg2 ps2 =>
        refine vc_nextNodeLocal_recv_of _ _ _ _ _ dest _ cr2 src2 msg2 ps2 rfl
          ?_
        simp only [EnumeratedNetwork.transitionEvent] at hmro ⊢
        have hv' := hmro.2.1
        have hs' := hmro.2.2.1
        simp only [applyCodec] at hv' hs' ⊢
        simpa [AbstractHSViewChangeVote.proxy,
          AbstractHSViewChangeVote.summarize, hv', hs'] using hmro
    have hnv := reachable_node_next_local_new_view_receive args dest h1 hv h2
      (by rw [hb]; trivial) hctx
    simp only at hnv
    rw [interpret_next_dest args dest ctx _ hb hv,
      abstract_nextNode_dest args dest ctx _ hb hv.1,
      interpretNodeHelper_nvrecv, hrecv, hn'] at hnv
    have hres := task_nvrecv_or_commit _ _ _ _ _ dest ctx cr src msg ps hb
      hnv.symm (by simpa [AbstractHotStuffView.proxy, interpretNode,
        interpretNodeHelper] using hnr)
    simp only [hb, interpretNode] at hres
    exact hres

theorem vc_nextNodeLocal_send_of {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHSViewChangeVote.StateProxy Private)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce)
    (h : AbstractHSViewChangeVote.NodeFirstSendOk st tr ∨
      (match tr.base, EnumeratedNetwork.transitionEvent crypto tr.base with
        | .local_ _ _ (.message _ _ lmsg _), .message emsg sigs =>
          (vv.vote lmsg sigs).isSome = true ∧
          (vv.vote lmsg sigs).get!.src < st.size ∧
          (codec.dec emsg).isSome = true ∧
          AbstractHSViewChangeVote.NodeEarlySendOk vv (vv.vote lmsg sigs).get!
            st tr
        | _, _ => False)) :
    (AbstractHSViewChangeVote.nextNodeLocal vv crypto codec st tr).send.isSome =
      true := by
  obtain ⟨base, abs⟩ := tr
  rcases h with h | h
  · cases base with
    | global g => simp [AbstractHSViewChangeVote.NodeFirstSendOk] at h
    | local_ d c l =>
      cases l with
      | timeout t =>
        have hto := h.1
        simp only [AbstractHSViewChangeVote.nextNodeLocal,
          AbstractHSViewChangeVote.InterruptWakeOk, hto, h]
        simp
      | interrupt => simp [AbstractHSViewChangeVote.NodeFirstSendOk] at h
      | message cr src msg ps =>
        simp [AbstractHSViewChangeVote.NodeFirstSendOk] at h
  · cases base with
    | global g => exact h.elim
    | local_ d c l =>
      cases l with
      | timeout t => exact h.elim
      | interrupt => exact h.elim
      | message cr src msg ps =>
        simp only [EnumeratedNetwork.transitionEvent] at h
        obtain ⟨hv, hs, hd, he⟩ := h
        have hmo := he.1
        simp only [AbstractHSViewChangeVote.nextNodeLocal,
          AbstractHSViewChangeVote.InterruptWakeOk,
          AbstractHSViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent]
        simp [hv, hs, hd, hmo.1, hmo, he]

theorem task_send_fair_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (idf : NodeID)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hstab : args.st.stable = true) (hidl : idf < args.st.nodes.length)
    (hids : args.st.nodes[idf]!.isSome = true)
    (hns : args.st.nodes[idf]!.get!.second.send.isSome = false)
    (hsn : AbstractHotStuffView.SomeNodeStarted
      (ProofBuilder.semiInterpretNodes interpretNode args.codec args.st))
    (hlive : AbstractHotStuffView.LiveStep
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy })
    (hLMV : CommitLeftMayVote args) (hSNC : StepNoCommit args)
    (hF : Fair args.pcall0 args.crypto args.codec args.ctx0
      (.second (.sendF idf)) args.st (restrictedTransition args)) :
    ∃ m, (next args).nodes[idf]! = some m ∧ m.second.send.isSome = true := by
  have hl := ProofBuilder.semiInterpretNodes_spec interpretNode args.codec
    args.st
  have hl2 := AbstractProtocol2Sum.nodes2_spec args.st.nodes
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hids
  have hn' : args.st.nodes[idf]!.get! = n := by rw [hn]; rfl
  rw [hn'] at hns
  have hes : AbstractHSViewChangeVote.ExistsStarted
      (AbstractProtocol2Sum.state2 args.st).nodes := by
    rw [AbstractHSViewChangeVote.existsStarted_iff]
    obtain ⟨sid, hsl', hss, hsv⟩ :=
      (AbstractHotStuffView.someNodeStarted_iff _).1 hsn
    rw [hl] at hsl'
    rw [semiInterpretNodes_getElem!] at hss hsv
    cases hm : args.st.nodes[sid]! with
    | none => rw [hm] at hss; simp at hss
    | some m =>
      rw [hm] at hsv
      refine ⟨sid, by simpa [AbstractProtocol2Sum.state2] using hsl', ?_, ?_⟩
      · simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hm,
          Option.map_some, Option.isSome_some]
      · simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hm,
          Option.map_some, Option.get!_some]
        simpa [interpretNodeHelper] using hsv
  have hpre : idf < (AbstractProtocol2Sum.state2 args.st).nodes.length ∧
      (AbstractProtocol2Sum.state2 args.st).nodes[idf]!.isSome = true ∧
      (AbstractProtocol2Sum.state2
          args.st).nodes[idf]!.get!.send.isNone = true ∧
      AbstractHSViewChangeVote.ExistsStarted
        (AbstractProtocol2Sum.state2 args.st).nodes ∧
      (AbstractProtocol2Sum.state2 args.st).stable = true ∧
      AbstractHSViewChangeVote.LiveStep (AbstractProtocol2Sum.state2 args.st)
        (AbstractProtocol2Sum.transition2 args.codec args.ctx0 args.st
          (restrictedTransition args)) := by
    simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn, ← hl2,
      Option.map_some, Option.isSome_some, Option.get!_some]
    exact ⟨hidl, trivial, by simpa using hns, hes, hstab,
      task_vc_liveStep args h1 h2 hlive hLMV hSNC args.ctx0⟩
  simp only [Fair, AbstractProtocol2Sum.Fair, AbstractHSViewChangeVote.spec,
    ProofBuilder.Vertex.build, AbstractHSViewChangeVote.Fair] at hF
  replace hF := AbstractHSViewChangeVote.fairHelper_sendF_apply hF
  dsimp only at hF
  cases hb : args.tr.base with
  | global g =>
    simp only [hb, AbstractProtocol2Sum.transition2, restrictedTransition,
      ProofBuilder.restrictTransition, AbstractProtocol2Sum.wrapTransition,
      AbstractProtocol2Sum.lockstep2] at hF hpre
    exact (hF hpre).elim
  | local_ dest ctx l =>
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    swap
    · exfalso
      rw [task_t2_none args dest ctx l hb hv h2 args.ctx0] at hF hpre
      obtain ⟨l', e⟩ := lockstep2_local args.codec dest args.ctx0 l
      simp only [e] at hF hpre
      obtain ⟨rfl, -⟩ := hF hpre
      exact hv ⟨hidl, hids⟩
    obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    rw [task_t2_local args dest ctx l hb q hq hv args.ctx0] at hF hpre
    generalize hC : HotStuffViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
        ctx = C at hF hpre
    obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest C l
    rw [e2] at hF hpre
    simp only at hF
    obtain ⟨rfl, hsend⟩ := hF hpre
    refine ⟨stepNode args dest ctx, ?_, ?_⟩
    · rw [next_nodes, nextNodes_getElem!, hb]
      simp only [hv, and_self, ↓reduceIte]
    have hT2 : transition2 args.crypto args.codec args.tr args.ctx0 args.qy =
        { base := .local_ dest C.second l2, abs := args.tr.abs.second } := by
      rw [← e2, ← hC]
      simp only [transition2, hb, hq]
    simp only [stepNode]
    rw [hT2, proxy2_eq_proxy args.crypto _ args.st
        ⟨.local_ dest C.second l2, args.tr.abs.second⟩ _, hn']
    apply vc_nextNodeLocal_send_of
    have e : (AbstractProtocol2Sum.state2 args.st).nodes[dest]!.get! =
        n.second := by
      simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
        Option.map_some, Option.get!_some]
    rw [e] at hsend
    rcases hsend with hf | ⟨hvs, hsrc, hes'⟩
    · left; exact hf
    · right
      cases l2 with
      | interrupt => simp at hvs
      | timeout t => simp at hvs
      | message cr src msg ps =>
        have hdec : ((AbstractProtocol2Sum.codec2 args.codec).dec
            msg).isSome = true := by
          cases l with
          | interrupt => simp [AbstractProtocol2Sum.lockstep2] at e2
          | timeout t => simp [AbstractProtocol2Sum.lockstep2] at e2
          | message cr' src' msg' ps' =>
            simp only [AbstractProtocol2Sum.lockstep2] at e2
            cases hd : args.codec.dec msg' with
            | none => simp [hd] at e2
            | some u =>
              cases u with
              | first b => simp [hd] at e2
              | second v =>
                simp only [hd, EnumeratedNetwork.Transition.local_.injEq,
                  true_and, EnumeratedNetwork.LocalTransition.message.injEq]
                  at e2
                obtain ⟨-, -, rfl, -⟩ := e2
                simp [AbstractProtocol2Sum.codec2,
                  AbstractProtocol2Sum.decode2, SumCodec2.decode2, hd]
        simp only [EnumeratedNetwork.transitionEvent] at hvs hsrc hes' ⊢
        exact ⟨hvs, hsrc, hdec, hes'⟩

theorem task_relay_fair_transfer {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (tdest : NodeID)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args)
    (hF : Fair args.pcall0 args.crypto args.codec args.ctx0
      (.second (.relayF tdest)) args.st (restrictedTransition args)) :
    AbstractHotStuffView.Fair ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec (.relayF tdest)
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy } := by
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length = args.st.nodes.length := by
    simp [ProofBuilder.semiInterpretNodes]
  have hl2 := AbstractProtocol2Sum.nodes2_spec args.st.nodes
  rw [AbstractHotStuffView.Fair, AbstractHotStuffView.fairHelper_old]
  dsimp only
  rintro ⟨htd, hts, hne, her, hsn, hstab⟩
  have hes : AbstractHSViewChangeVote.ExistsStarted
      (AbstractProtocol2Sum.state2 args.st).nodes := by
    rw [AbstractHSViewChangeVote.existsStarted_iff]
    obtain ⟨sid, hsl', hss, hsv⟩ :=
      (AbstractHotStuffView.someNodeStarted_iff _).1 hsn
    simp only [ProofBuilder.semiInterpretStateExtra, hl] at hsl' hss hsv
    rw [semiInterpretNodes_getElem!] at hss hsv
    cases hm : args.st.nodes[sid]! with
    | none => rw [hm] at hss; simp at hss
    | some m =>
      rw [hm] at hsv
      refine ⟨sid, by simpa [AbstractProtocol2Sum.state2] using hsl', ?_, ?_⟩
      · simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hm,
          Option.map_some, Option.isSome_some]
      · simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hm,
          Option.map_some, Option.get!_some]
        simpa [interpretNodeHelper] using hsv
  simp only [ProofBuilder.semiInterpretStateExtra, hl,
    semiInterpretNodes_getElem!, Option.isSome_map] at htd hts hne her hstab
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hts
  have hn' : args.st.nodes[tdest]!.get! = n := by rw [hn]; rfl
  rw [hn] at hne
  simp only [Option.map_some, Option.get!_some, interpretNode,
    interpretNodeHelper, Option.isNone_map] at hne
  simp only [interpretExtra] at her
  have hn2 : HonestNode (AbstractProtocol2Sum.state2 args.st).nodes tdest
      n.second := by
    rw [honestNode_iff_getElem!]
    simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
      Option.map_some]
  have hne0 := Option.isNone_iff_eq_none.1 hne
  simp only [Fair, AbstractProtocol2Sum.Fair, AbstractHSViewChangeVote.spec,
    ProofBuilder.Vertex.build, AbstractHSViewChangeVote.Fair] at hF
  have hent := AbstractHSViewChangeVote.relayFair_enters hF hn2 hne her hes
    hstab
  cases hb : args.tr.base with
  | global g =>
    simp only [hb, AbstractProtocol2Sum.transition2, restrictedTransition,
      ProofBuilder.restrictTransition, AbstractProtocol2Sum.wrapTransition,
      AbstractProtocol2Sum.lockstep2] at hent
    simp [AbstractHSViewChangeVote.nextNode, hne0] at hent
  | local_ dest ctx l =>
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    swap
    · exfalso
      by_cases hdt : tdest = dest
      · subst hdt; exact hv ⟨htd, by rw [hn]; rfl⟩
      · rw [task_t2_none args dest ctx l hb hv h2 args.ctx0] at hent
        obtain ⟨l', e⟩ := lockstep2_local args.codec dest args.ctx0 l
        simp [e, AbstractHSViewChangeVote.nextNode, hdt, hne0] at hent
    obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    rw [task_t2_local args dest ctx l hb q hq hv args.ctx0] at hent
    obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest
      (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l))
          q ctx) l
    rw [e2] at hent
    have hdt : dest = tdest := by
      by_contra hdt
      simp [AbstractHSViewChangeVote.nextNode, Ne.symm hdt, hne0] at hent
    subst hdt
    have hT2 : transition2 args.crypto args.codec args.tr args.ctx0
        args.qy =
          { base := .local_ dest
              (HotStuffViewImplementation.context args.codec
                (EnumeratedNetwork.transitionEvent args.crypto
                  (.local_ dest ctx l)) q ctx).second l2,
            abs := args.tr.abs.second } := by
      simp only [transition2, hb, hq, e2]
    have hvp : (stepNode args dest ctx).second.vproof.isSome = true := by
      simp only [stepNode]
      rw [hT2, proxy2_eq_proxy args.crypto _ args.st
        ⟨.local_ dest _ l2, args.tr.abs.second⟩ _, hn']
      have e : (AbstractProtocol2Sum.state2 args.st).nodes[dest]!.get! =
          n.second := by
        simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
          Option.map_some, Option.get!_some]
      simpa [AbstractHSViewChangeVote.nextNode, applyCodec] using hent
    have hnv := congrArg AbstractHotStuffView.Node.eproof
      (reachable_node_next_local args dest h1 hv h2 (by rw [hb]; trivial) hctx)
    rw [hn'] at hnv
    have hnode : (ProofBuilder.semiInterpretStateExtra args.codec
        interpretExtra interpretNode args.st).nodes[dest]!.get! =
          interpretNode args.codec args.st dest n := by
      simp only [ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, hn, Option.map_some, Option.get!_some,
        interpretNode]
    rw [hb] at hnv
    rw [hnode, ← hnv, interpret_next_dest args dest ctx _ hb hv]
    simpa [interpretNodeHelper] using hvp

theorem reachable_task {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (atask : AbstractHotStuffView.Task)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (next args))
    (hctx : ContextStepArgs args) (hLMV : CommitLeftMayVote args) :
    let (amu, ctask) := measure_ args.codec atask args.st
    let (amu', ctask') := measure_ args.codec atask (next args)
    AbstractHotStuffView.Fair ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec atask
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy } ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.crypto args.codec args.ctx0) ctask
        args.st (restrictedTransition args) ∧
      amu = amu' ∧ ctask = ctask') := by
  cases atask with
  | commitF tdest => exact reachable_task_commit args tdest h1 h2 h3 hctx hLMV
  | relayF tdest =>
    simp only [measure_]
    by_cases hF : Fair args.pcall0 args.crypto args.codec args.ctx0
        (.second (.relayF tdest)) args.st (restrictedTransition args)
    · exact Or.inl (task_relay_fair_transfer args tdest h1 h2 hctx hF)
    · exact Or.inr (Or.inr ⟨hF, trivial, trivial⟩)
  | terminateF tdest =>
  generalize hM : measure_ args.codec (.terminateF tdest) args.st = M
  generalize hM' : measure_ args.codec (.terminateF tdest) (next args) = M'
  obtain ⟨amu, ctask⟩ := M
  obtain ⟨amu', ctask'⟩ := M'
  dsimp only
  by_cases hAF : AbstractHotStuffView.Fair
    ((interpretPrivateCall args.pcall0) args.codec) args.crypto args.codec
    (.terminateF tdest)
    (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st)
    { base := args.tr.base,
      abs := interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy }
  · exact Or.inl hAF
  have hAF0 := hAF
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length = args.st.nodes.length := by
    simp [ProofBuilder.semiInterpretNodes]
  rw [AbstractHotStuffView.Fair, AbstractHotStuffView.fairHelper_old] at hAF
  simp only [Classical.not_imp] at hAF
  obtain ⟨⟨htd, hts, -, -, hsn, hnhc, hstab, hlive⟩, -⟩ := hAF
  have hSNC := task_stepNoCommit args hnhc
  simp only [ProofBuilder.semiInterpretStateExtra, hl,
    semiInterpretNodes_getElem!, Option.isSome_map] at htd hts hstab
  have hst' := task_next_stable_mono args hstab
  by_cases hmaj : MajorityViewChangeSent args.st.nodes
  · have hmaj' := (viewChange_sent_monotonic_aux args).2.2 hmaj
    simp only [measure_, hstab, hmaj, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, not_true_eq_false, Prod.mk.injEq] at hM
    simp only [measure_, hst', hmaj', Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, not_true_eq_false, Prod.mk.injEq] at hM'
    obtain ⟨rfl, rfl⟩ := hM
    obtain ⟨rfl, rfl⟩ := hM'
    by_cases hF : Fair args.pcall0 args.crypto args.codec args.ctx0
        (.second (.receiveF tdest)) args.st (restrictedTransition args)
    · exact absurd
        (task_receive_fair_transfer args tdest h1 h2 hctx hLMV hmaj hF) hAF0
    · exact Or.inr (Or.inr ⟨hF, rfl, rfl⟩)
  · obtain ⟨hidl, hids, hns, hdec, hle⟩ :=
        task_send_measure args tdest hstab hmaj ⟨htd, hts⟩
    rw [hM, hM'] at hle
    rw [hM, hM'] at hdec
    simp only [measure_, hstab, hmaj, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, not_false_eq_true, Prod.mk.injEq] at hM
    obtain ⟨-, rfl⟩ := hM
    by_cases hF : Fair args.pcall0 args.crypto args.codec args.ctx0
        (.second (.sendF (SeqUtil.find (Partition.compl_
          (nodesViewChangeSent args.st.nodes)
            (AbstractHotStuffView.seqHonest args.st.nodes))))) args.st
        (restrictedTransition args)
    · exact Or.inr (Or.inl (hdec
          (task_send_fair_step args _ h1 h2 hstab hidl hids hns hsn hlive hLMV hSNC hF)))
    · rcases hle with hlt | heq
      · exact Or.inr (Or.inl hlt)
      · simp only [Prod.mk.injEq] at heq
        exact Or.inr (Or.inr ⟨hF, heq.1, heq.2⟩)

end HotStuffViewRestriction
