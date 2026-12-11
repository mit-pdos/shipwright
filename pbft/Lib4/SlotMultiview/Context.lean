import Lib4.SlotMultiview.Step

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (ViewValue ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace SlotMultiviewRestriction

theorem context_purity {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : HonestDest st tr) (h3 : PI st)
    (h4 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    match tr.base with
    | .local_ _ ctx _ => HeldProofsOk pcall0 codec st ctx.checks
    | .global _ => True := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    have hpfs : AbstractSlotMultiview.ValidContextPfs
        (interpretPrivateCall pcall0 codec)
        (interpretPrivate st) (interpretExtraAt st) ctx.checks := h4.1
    have hprops : AbstractSlotMultiview.ValidContextProps
        (interpretPrivateCall pcall0 codec)
        (interpretPrivate st) (interpretExtraAt st) ctx.checks := h4.2.1
    intro e h
    refine ⟨fun hs => ?_, fun hs => ?_, fun id hid hn =>
        ⟨fun hv => ?_, fun hp => ?_⟩⟩
    · obtain ⟨⟨v, o⟩, hsv⟩ := Option.isSome_iff_exists.1 hs.1
      rw [hsv] at hs ⊢
      obtain ⟨pf, rfl⟩ := Option.isSome_iff_exists.1 hs.2
      exact hpfs (e, pf, v) (Or.inl ⟨h, hsv⟩)
    · obtain ⟨pf, hpf⟩ := hprops (e, _) ⟨h, hs, rfl⟩
      exact ⟨pf, hpf⟩
    · obtain ⟨⟨pf, v, o⟩, hvv⟩ := Option.isSome_iff_exists.1 hv
      have := hpfs (e, pf, v) (Or.inr
          ⟨id, hid, hn, Or.inl ⟨hv, by rw [hvv]; rfl, by rw [hvv]; rfl⟩⟩)
      rw [hvv]
      exact this.1
    · obtain ⟨⟨v, pf⟩, hpv⟩ := Option.isSome_iff_exists.1 hp
      have := hpfs (e, pf, v) (Or.inr ⟨id, hid, hn, Or.inr hpv⟩)
      rw [hpv]
      exact this

theorem good_step_is_early {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : PI st)
    (h5 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    StepGood pcall0 cparams crypto codec st tr qy := by
  have hp := context_purity pcall0 cparams crypto codec st tr qy h1 h3 h4 h5
  obtain ⟨-, -, -, -, a3, a4⟩ := ast_facts codec st
  refine ⟨h2, h3, h4.1, h4.2.2.2.2.2.2, hp, ?_⟩
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    have hr := (AbstractSlotMultiview.retireOk_iff _ _).1 h5.2.2.2.2
    rintro ⟨hd, hret⟩
    apply hr
    have hd' : dest < st.nodes.length := hd.1
    refine ⟨by simpa [aState, a3] using hd', ?_, ?_⟩
    · show (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st).nodes[dest]!.isSome = true
      rw [a4 dest hd', hd.2]; rfl
    · show (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st).nodes[dest]!.get!.retired = true
      rw [a4 dest hd', hd.2]
      simp only [↓reduceIte, Option.get!_some, interpretNodeAt,
          decide_eq_true_eq]
      exact hret

theorem child_context_ok {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : match tr.base with
      | .local_ _ ctx _ => HeldProofsOk pcall0 codec st ctx.checks
      | .global _ => True) :
    ∃ h : Dafny.IMap.Mem st.extra e,
      match tr.base with
      | .local_ _ ctx _ =>
        match qy with
        | some q =>
          let u := SlotMultiviewImplementation.unsealImpl q e ctx.checks
          AbstractEphemeralBroadcast.ValidContextExtra
              (Dafny.IMap.get st.extra e h) u ∧
          AbstractEphemeralBroadcast.ValidContextNodes (epochSt st e h).nodes u
        | none => False
      | .global _ => True := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact ⟨h1.1 e, trivial⟩
  | local_ dest ctx l =>
    refine ⟨h1.1 e, ?_⟩
    obtain ⟨hq1, hq2⟩ := h2
    have hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := h3
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 (hq1.1 hd)
    have hqp := hq2 q rfl
    simp only at hqp
    obtain ⟨hpm, hpe, -⟩ :=
        priv_unseal_matches pcall0 cparams crypto codec st dest _ q
        ctx.checks e h1 hqp
    have hu :
        ∀ pay, SlotMultiviewImplementation.unsealImpl q e ctx.checks pay () =
        privUnsealAt pcall0 codec (interpretPrivate st) ctx.checks e pay :=
          fun pay => (hpe pay).symm
    have hok := h4 e (h1.1 e)
    simp only
    refine
        ⟨fun hs => ?_, (AbstractEphemeralBroadcast.validContextNodes_iff _ _).2
        fun id hid => ?_⟩
    · have := hok.1 hs
      rw [hu]
      exact ⟨this.1, this.2.symm⟩
    · obtain ⟨_, hlen, hnodes⟩ := epoch_nodes st e h1
      have hid' : id < st.nodes.length := hlen ▸ hid.1
      have := hnodes id hid'
      split at this
      next hs =>
        obtain ⟨hn, hget⟩ := this
        intro hv
        rw [hget] at hv ⊢
        simp only [Option.get!_some] at hv ⊢
        rw [hu]
        exact ((hok.2.2 id ⟨hid', hs⟩ hn).1 hv)
      · rw [this] at hid; simp at hid

theorem epochTr_cases_a {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (dest : NodeID) (ctx : SlotMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (qy : Option Query) (e : Nat)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st (.local_ dest ctx l) qy)
    (h3 : HonestAt st dest) :
    ∃ q, qy = some q ∧
      (epochTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy
          e).abs = abs e ∧
      (((epochTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy
          e).base = .global .noop ∧
          ¬ ReachesAt codec ⟨.local_ dest ctx l, abs⟩ qy e) ∨
      ((epochTr pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy e).base =
          .local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l ∧
        ReachesAt codec ⟨.local_ dest ctx l, abs⟩ qy e)) := by
  obtain ⟨hq1, -⟩ := h2
  have hq : qy.isSome = true := hq1.1 h3
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 hq
  have hqm : QueryMatchesDest st ⟨.local_ dest ctx l, abs⟩ (some q) := by
    show (some q).isSome = true ↔ HonestAt st dest
    exact ⟨fun _ => h3, fun _ => rfl⟩
  have hsh := epochTr_shape pcall0 cparams crypto codec st _ (some q) e hqm
  refine ⟨q, rfl, hsh.1, ?_⟩
  have hb := hsh.2.2
  simp only at hb
  have hctx : epochCtxAt (M := M) pcall0 cparams crypto codec
      ⟨.local_ dest ctx l, abs⟩ (some q) e =
      SlotMultiviewImplementation.contextMap q ctx e := rfl
  simp only [epochBaseAt, hctx] at hb
  simp only [ReachesAt]
  cases l with
  | timeout time => exact Or.inr ⟨hb, Or.inl trivial⟩
  | message created src msg presigs =>
    simp only
    cases hdec : codec.dec msg with
    | none =>
      simp only [hdec] at hb
      exact Or.inl ⟨hb, by simp⟩
    | some m =>
      simp only [hdec] at hb
      by_cases hm : m.1 = e
      · simp only [hm, ↓reduceIte] at hb
        exact Or.inr ⟨hb, Or.inr (Or.inl hm)⟩
      · simp only [hm, ↓reduceIte] at hb
        exact Or.inl ⟨hb, by simp [hm]⟩
  | interrupt =>
    simp only at hb ⊢
    split_ifs at hb with hc
    · exact Or.inr ⟨hb, Or.inr (Or.inr ⟨rfl, trivial, hc.2⟩)⟩
    · refine Or.inl ⟨hb, ?_⟩
      rintro (h | h | ⟨-, -, hp, he⟩)
      · exact h
      · exact h
      · exact hc ⟨rfl, hp, he⟩

theorem epoch_roundFacts_a {P Nonce : Type} (st : State P) (e : Nat)
    (h1 : InvarAt st) (u : PreprepareAPI.UnsealQ)
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (n : AbstractEphemeralBroadcast.Node) :
    AbstractEphemeralBroadcast.leader (epochSt st e (h1.1 e)).extra.params
        (epochSt st e (h1.1 e)).nodes.length =
      AbstractSlotMultiview.leader (interpretParams st) st.nodes.length e ∧
    ((AbstractEphemeralBroadcast.proxy u pcall crypto (epochSt st e (h1.1 e))
      n).leaderok = true ↔ RoundLeaderOk st e) ∧
    (AbstractEphemeralBroadcast.SomeVoted (epochSt st e (h1.1 e)).nodes ↔
        SomeVotedAt st e) := by
  obtain ⟨h, hlen, hnodes⟩ := epoch_nodes st e h1
  obtain ⟨_, hL, -⟩ := leader_match st e h1
  have hL' :
      AbstractEphemeralBroadcast.leader (epochSt st e (h1.1 e)).extra.params
      (epochSt st e (h1.1 e)).nodes.length =
      AbstractSlotMultiview.leader (interpretParams st) st.nodes.length e := hL
  refine ⟨hL', ?_, ?_⟩
  · simp only [AbstractEphemeralBroadcast.proxy_old, decide_eq_true_eq, hL',
      RoundLeaderOk, LeaderOk, RoundLeaderRetired]
    rw [hlen]
    generalize AbstractSlotMultiview.leader (interpretParams st)
        st.nodes.length e = L
    constructor
    · rintro ⟨hl, hs, hr⟩
      have := hnodes L hl
      split at this
      next hsl =>
        obtain ⟨hn, hx⟩ := this
        refine ⟨⟨hl, hsl⟩, fun ⟨_, _, hn', hr'⟩ => hr ?_⟩
        rw [hx]; exact hr'
      · rw [this] at hs; simp at hs
    · rintro ⟨⟨hl, hsl⟩, hnr⟩
      have := hnodes L hl
      simp only [hsl, ↓reduceIte] at this
      obtain ⟨hn, hx⟩ := this
      refine ⟨hl, by rw [hx]; rfl, ?_⟩
      rw [hx]
      exact fun hr => hnr ⟨hl, hsl, hn, hr⟩
  · simp only [AbstractEphemeralBroadcast.someVoted_iff, SomeVotedAt, HonestAt]
    rw [hlen]
    constructor
    · rintro ⟨i, hi, hs, hv⟩
      have := hnodes i hi
      split at this
      next hsi =>
        obtain ⟨hn, hx⟩ := this
        rw [hx] at hv
        exact ⟨i, ⟨hi, hsi⟩, hn, hv⟩
      · rw [this] at hs; simp at hs
    · rintro ⟨i, ⟨hi, hsi⟩, hn, hv⟩
      have := hnodes i hi
      simp only [hsi, ↓reduceIte] at this
      obtain ⟨hn', hx⟩ := this
      refine ⟨i, hi, by rw [hx]; rfl, ?_⟩
      rw [hx]; exact hv

theorem epoch_reached_a {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (dest : NodeID) (ctx : SlotMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (q : Query) (e : Nat) (h1 : InvarAt st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st (.local_ dest ctx l) (some q))
    (hd : HonestAt st dest)
    (h6 : HeldProofsOk pcall0 codec st ctx.checks)
    (h7 : RetireOkAt st ⟨.local_ dest ctx l, abs⟩)
    (hb : (epochTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q) e).base =
      .local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l)
    (habs : (epochTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q) e).abs = abs e)
    (hr : ReachesAt codec ⟨.local_ dest ctx l, abs⟩ (some q) e) :
    ∃ hn : Dafny.IMap.Mem st.nodes[dest]!.get! e,
      epochTr pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ (some q) e =
        ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
            abs e⟩ ∧
      (dest < (epochSt st e (h1.1 e)).nodes.length ∧
        (epochSt st e (h1.1 e)).nodes[dest]!.isSome = true) ∧
      (epochSt st e (h1.1 e)).nodes[dest]! =
        some (Dafny.IMap.get st.nodes[dest]!.get! e hn) ∧
      RoundCtxGood (epochSt st e (h1.1 e))
        ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l, abs e⟩
        (Dafny.IMap.get st.nodes[dest]!.get! e hn) ∧
      (AbstractEphemeralBroadcast.Retiring st.time
          (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
            abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce) ↔
        RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ (some q) e) := by
  obtain ⟨_, hlen, hnodes⟩ := epoch_nodes st e h1
  have hdn := hnodes dest hd.1
  simp only [hd.2, ↓reduceIte] at hdn
  obtain ⟨hn, hdn⟩ := hdn
  refine ⟨hn, ?_, ⟨hlen ▸ hd.1, by rw [hdn]; rfl⟩, hdn, ?_, ?_⟩
  · rw
      [show epochTr pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ (some q) e =
      ⟨(epochTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          (some q) e).base,
        (epochTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            (some q) e).abs⟩ from rfl,
      hb, habs]
  · obtain ⟨_, hcc⟩ :=
      child_context_ok pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q) e h1 h2 hd h6
    simp only at hcc
    refine ⟨hcc.1, hcc.2, ?_⟩
    intro hret
    apply h7 ⟨hd, e, hn, hret⟩
  · exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩

theorem epoch_step_extra_honest {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h6 : match tr.base with
      | .local_ _ ctx _ => HeldProofsOk pcall0 codec st ctx.checks
      | .global _ => True)
    (h7 : RetireOkAt st tr) :
    ∃ h : Dafny.IMap.Mem st.extra e,
      match tr.base with
      | .local_ dest ctx l =>
        let x := Dafny.IMap.get st.extra e h
        let x' := epochExtraNext pcall0 cparams crypto codec st tr qy e h
        let priv := interpretPrivate st
        let checks := ctx.checks
        let msgE : Prop := match l with
          | .message _ _ msg _ =>
            (match codec.dec msg with | some m => m.1 = e | none => False)
          | _ => False
        let propE : Prop := (match l with | .interrupt => True | _ => False) ∧
          (match ctx.interrupt
              () with | .propose _ _ => True | .noop => False) ∧
          e = ctx.epoch
        let ret := RetiresAt st codec tr qy e
        let lret : Prop := ret ∧
          dest = AbstractSlotMultiview.leader (interpretParams st)
            st.nodes.length e ∧
          RoundLeaderOk st e
        x'.params = x.params ∧
        (¬ lret ∧ x.send.isSome = true → x'.send = x.send) ∧
        (lret → x'.send.isNone = true ∨
          (x.send.isSome = true ∧ x'.send = some (x.send.get!.1, none))) ∧
        (lret ∧ x.send.isSome = true ∧ SomeVotedAt st e → x'.send =
            some (x.send.get!.1, none)) ∧
        (ret → x'.deadline =
          (if ¬ lret ∧ (tr.abs e).deadline.isSome = true ∧
              (if x.deadline.isSome = true then
                 (tr.abs e).deadline = x.deadline ∨
                 (st.time ≤ (tr.abs e).deadline.get! ∧
                     (tr.abs e).deadline.get! ≤ x.deadline.get!)
               else AbstractEphemeralBroadcast.ValidAcquireDeadline
                     (tr.abs e).deadline st.time
                 st.delay)
           then (tr.abs e).deadline else none)) ∧
        (x.send.isNone = true ∧ x'.send.isSome = true → (propE ∧
            (match ctx.interrupt () with
             | .propose val pay => x'.send = some (val, some pay)
             | .noop => False)) ∨
          (msgE ∧ ∃ pf : ViewProof,
            (privUnsealAt pcall0 codec priv checks e pf).isSome = true ∧
            x'.send = some
              ((privUnsealAt pcall0 codec priv checks e pf).get!.1, none))) ∧
        (¬ msgE ∧ ¬ propE ∧ ¬ (match l with | .timeout _ => True | _ => False) →
            x' = x)
      | .global _ => True := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact ⟨h1.1 e, trivial⟩
  | local_ dest ctx l =>
    refine ⟨h1.1 e, ?_⟩
    have hd : HonestAt st dest := h3
    obtain ⟨q, rfl, habs, hcase⟩ :=
      epochTr_cases_a pcall0 cparams crypto codec st dest ctx l abs qy e h2 hd
    dsimp only
    rcases hcase with ⟨hb, hnr⟩ | ⟨hb, hr⟩
    · have hx' : epochExtraNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ (some q) e
          (h1.1 e) = Dafny.IMap.get st.extra e (h1.1 e) := by
        simp only [epochExtraNext, hb]
      rw [hx']
      have hnret : ¬ RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ (some q) e :=
          fun h => hnr h.1
      refine ⟨rfl, fun _ => rfl, fun h => absurd h.1 hnret,
        fun h => absurd h.1.1 hnret,
        fun h => absurd h hnret, fun ⟨hs, hs'⟩ => ?_, fun _ => rfl⟩
      rw [Option.isNone_iff_eq_none] at hs; simp [hs] at hs'
    · obtain ⟨hn, hT, hreq, hdn, -, hRet⟩ :=
        epoch_reached_a pcall0 cparams crypto codec st dest
        ctx l abs q e h1 h2 hd h6 h7 hb habs hr
      have hx' : epochExtraNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ (some q) e
          (h1.1 e) = AbstractEphemeralBroadcast.nextBase
            (pcall0 (JoinProgram.codecAt codec e)) crypto
            (JoinProgram.codecAt codec e) (epochSt st e (h1.1 e))
            ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e)
                l, abs e⟩ := by
        simp only [epochExtraNext, hT]
      rw [hx']
      have R := round_extra_step pcall0 crypto (JoinProgram.codecAt codec e)
        (epochSt st e (h1.1 e))
        ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l, abs e⟩
          hreq
      have hnode : (epochSt st e (h1.1 e)).nodes[dest]!.get! =
          Dafny.IMap.get st.nodes[dest]!.get! e hn := by rw [hdn]; rfl
      simp only [hnode] at R
      obtain ⟨hL, hLok, hSV⟩ := epoch_roundFacts_a st e h1
        (SlotMultiviewImplementation.contextMap q ctx e).unseal_
          (pcall0 (JoinProgram.codecAt codec e))
        crypto (Dafny.IMap.get st.nodes[dest]!.get! e hn)
      obtain ⟨r1, -, -, r7, r8, r9, -, r12⟩ := R
      have hlret :
            (AbstractEphemeralBroadcast.Retiring (epochSt st e (h1.1 e)).time
            (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
              abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce) ∧
          (AbstractEphemeralBroadcast.proxy
            (SlotMultiviewImplementation.contextMap q ctx e).unseal_
            (pcall0 (JoinProgram.codecAt codec e)) crypto
              (epochSt st e (h1.1 e))
            (Dafny.IMap.get st.nodes[dest]!.get! e hn)).leaderok = true ∧
          dest = AbstractEphemeralBroadcast.leader
            (epochSt st e (h1.1 e)).extra.params
            (epochSt st e (h1.1 e)).nodes.length) ↔
          (RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ (some q) e ∧
            dest = AbstractSlotMultiview.leader (interpretParams st)
              st.nodes.length e ∧
            RoundLeaderOk st e) := by
        rw [hL, hLok]
        exact ⟨fun ⟨a, b, c⟩ => ⟨hRet.1 a, c, b⟩, fun ⟨a, b, c⟩ =>
            ⟨hRet.2 a, c, b⟩⟩
      have hvoted : SomeVotedAt st e → (AbstractEphemeralBroadcast.proxy
          (SlotMultiviewImplementation.contextMap q ctx e).unseal_
          (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e (h1.1 e))
          (Dafny.IMap.get st.nodes[dest]!.get! e hn)).xz.voted = true := by
        intro hv
        simp [AbstractEphemeralBroadcast.proxy_old,
            AbstractEphemeralBroadcast.summarize, hSV.2 hv]
      generalize AbstractEphemeralBroadcast.nextBase
        (pcall0 (JoinProgram.codecAt codec e)) crypto
        (JoinProgram.codecAt codec e) (epochSt st e (h1.1 e))
        ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
            abs e⟩ = x' at r1 r7 r8 r9 r12 ⊢
      refine ⟨r1, fun ⟨hnl, hs⟩ => r7 ⟨fun h => hnl (hlret.1 h), hs⟩,
        fun hl => ?_, fun ⟨hl, hs, hv⟩ => ?_, fun hret => ?_,
          fun ⟨hs, hs'⟩ => ?_,
        fun ⟨hm, hp, ht⟩ => ?_⟩
      · have := r8 (hlret.2 hl)
        split at this
        · rename_i hc; exact Or.inr ⟨hc.1, this⟩
        · exact Or.inl this
      · have := r8 (hlret.2 hl)
        rw [ite_eq_left ⟨hs, Or.inl (hvoted hv)⟩] at this
        exact this
      · rw [r12 (hRet.2 hret)]
        simp only [hlret]
        rfl
      · by_cases hl : RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ (some q) e ∧
            dest = AbstractSlotMultiview.leader (interpretParams st)
              st.nodes.length e ∧
            RoundLeaderOk st e
        · have := r8 (hlret.2 hl)
          have hs0 : (Dafny.IMap.get st.extra e (h1.1 e)).send = none :=
              Option.isNone_iff_eq_none.1 hs
          rw [ite_eq_right (by simp [epochSt, hs0])] at this
          rw [Option.isNone_iff_eq_none] at this; simp [this] at hs'
        · rcases r9 ⟨fun h => hl (hlret.1 h), hs, hs'⟩ with ⟨hh, hi⟩ | ⟨hm, hx⟩
          · left
            obtain ⟨hli, -, -, -, hci⟩ := hh
            cases l with
            | interrupt =>
              rcases hr with h | h | ⟨-, -, hp, he⟩
              · exact absurd h id
              · exact absurd h id
              · refine ⟨⟨trivial, hp, he⟩, ?_⟩
                simp only [SlotMultiviewImplementation.contextMap,
                  SlotMultiviewImplementation.interruptImpl, he,
                    ↓reduceIte] at hi hci
                revert hci hi
                cases ctx.interrupt () <;> simp
            | _ => exact absurd hli id
          · right
            obtain ⟨hlm, -, -, -, -, hpp⟩ := hm
            cases l with
            | message c s msg presigs =>
              refine ⟨?_, ?_⟩
              · rcases hr with h | h | ⟨-, h, -⟩
                · exact absurd h id
                · exact h
                · exact absurd h id
              · simp only [EnumeratedNetwork.transitionEvent] at hx hpp
                obtain ⟨hpm, -, -⟩ :=
                  priv_unseal_matches pcall0 cparams crypto codec st dest
                  (EnumeratedNetwork.transitionEvent crypto
                      (.local_ dest ctx (.message c s msg presigs))) q
                  ctx.checks e h1 ((h2.2 q rfl))
                refine ⟨((pcall0 (JoinProgram.codecAt codec e)).pproof
                  (SlotMultiviewImplementation.contextMap q ctx e).unseal_
                  (epochSt st e (h1.1 e)).extra.priv dest msg
                  (EnumeratedNetwork.signMessages crypto presigs s)).get!, ?_⟩
                rw [hpm]
                exact ⟨hpp.2, hx⟩
            | _ => exact absurd hlm id
      · exfalso
        rcases hr with h | h | ⟨-, h⟩
        · exact ht h
        · exact hm h
        · exact hp h

theorem epoch_step_other_node {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (e : Nat) (h1 : InvarAt st)
    (h2 : QueryMatchesDest st tr qy) (h3 : HonestAt st id)
    (h4 : match tr.base with | .local_ dest _ _ => id ≠
                              dest | .global _ => True) :
    ∃ (h : Dafny.IMap.Mem st.extra e)
      (hn : Dafny.IMap.Mem st.nodes[id]!.get! e),
      epochNodeNext pcall0 cparams crypto codec st tr qy id
          (Dafny.IMap.get st.nodes[id]!.get! e hn) e h =
        Dafny.IMap.get st.nodes[id]!.get! e hn := by
  refine ⟨h1.1 e, h1.2.1 id e h3, ?_⟩
  have hsh := epochTr_shape pcall0 cparams crypto codec st tr qy e h2
  have hkey : ∀ (trk : AbstractEphemeralBroadcast.Transition P Nonce) stk n,
      (match trk.base with | .local_ d _ _ => id ≠ d | .global _ => True) →
      AbstractEphemeralBroadcast.nextNode (pcall0 (JoinProgram.codecAt codec e))
        crypto (JoinProgram.codecAt codec e) stk trk id n = n := by
    intro trk stk n h
    obtain ⟨b, a⟩ := trk
    cases b <;> simp_all [AbstractEphemeralBroadcast.nextNode]
  have hb : match (epochTr pcall0 cparams crypto codec st tr qy e).base with
      | .local_ d _ _ => id ≠ d | .global _ => True := by
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g =>
      simp only at hsh
      rw [hsh.2.1]; trivial
    | local_ dest ctx l =>
      simp only at hsh h4
      rw [hsh.2.2]
      unfold epochBaseAt
      cases l with
      | timeout time => exact h4
      | message created src msg presigs =>
        cases hdec : codec.dec msg with
        | none => simp only [hdec]
        | some m => simp only [hdec]; split_ifs <;> simp [h4]
      | interrupt =>
        simp only
        split_ifs <;> simp [h4]
  unfold epochNodeNext
  dsimp only
  split
  · rfl
  · exact hkey _ _ _ hb

theorem is_some_is_none {α : Type} {o : Option α}
    (h : o.isSome = true ∧ o.isNone = true) : False := by
  cases o <;> simp_all

theorem commitOf_is_some_iff {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (checks : SlotMultiviewAPI.Checks)
    (st : State P) (dest : NodeID) (msg : Runtime.Message)
    (sigs : List Signature)
    (e : Nat) (m : Message M) (u : PreprepareAPI.UnsealQ)
    (hd : HonestAt st dest) (hdec : codec.dec msg = some m) (hm : m.1 = e)
    (hpe : AbstractEphemeralBroadcast.UnsealEquivalence
      (privUnsealQ pcall0 codec (interpretPrivate st) checks e) u)
    (hpc : AbstractEphemeralBroadcast.CheckViewProofEquivalence
      (EphemeralBroadcastAPI.checkViewProof
          (privUnsealQ pcall0 codec (interpretPrivate st) checks e))
      (EphemeralBroadcastAPI.checkViewProof u))
    (hvpe : AbstractEphemeralBroadcast.PrivateCallViewProofEquivalence
      (pcall0 (JoinProgram.codecAt codec e)).vproof)
    (hphe : AbstractEphemeralBroadcast.PrivateCallPhaseEquivalence
      (pcall0 (JoinProgram.codecAt codec e)).phase)
    (he : Dafny.IMap.Mem st.extra e)
    (hn : Dafny.IMap.Mem st.nodes[dest]!.get! e) :
    ((commitOf pcall0 codec checks (interpretPrivate st) dest msg sigs).isSome =
      true ↔ AbstractEphemeralBroadcast.CommitReceiveTransitionOk
        (JoinProgram.codecAt codec e) u
        (pcall0 (JoinProgram.codecAt codec e)) (csend (interpretPrivate st) e)
          st.nodes.length (Dafny.IMap.get st.extra e he).priv
          (Dafny.IMap.get st.nodes[dest]!.get! e hn) dest (.message msg sigs)) ∧
    ((commitOf pcall0 codec checks (interpretPrivate st) dest msg sigs).isSome =
      true → commitOf pcall0 codec checks (interpretPrivate st) dest msg sigs =
        csend (interpretPrivate st) e) := by
  subst hm
  have hiff := commit_receive_unsealEquivalent (JoinProgram.codecAt codec m.1)
    (privUnsealQ pcall0 codec (interpretPrivate st) checks m.1) u
    (pcall0 (JoinProgram.codecAt codec m.1)) (csend (interpretPrivate st) m.1)
      st.nodes.length
    (Dafny.IMap.get st.extra m.1 he).priv
      (Dafny.IMap.get st.nodes[dest]!.get! m.1 hn) dest
    (.message msg sigs) hpe hpc hvpe hphe
  have hc : Dafny.IMap.Mem (interpretPrivate st).extra m.1 ∧
      (dest < (interpretPrivate st).nodes.length ∧
        (interpretPrivate st).nodes[dest]!.isSome = true ∧
        Dafny.IMap.Mem (interpretPrivate st).nodes[dest]!.get! m.1) :=
          ⟨he, hd.1, hd.2, hn⟩
  unfold commitOf
  simp only [hdec]
  split
  · split
    next hcr =>
      have h' := hiff.1 hcr
      exact ⟨⟨fun _ => h', fun _ => hcr.2.1⟩, fun _ => rfl⟩
    next hcr =>
      exact ⟨⟨fun h => by simp at h, fun h => absurd (hiff.2 h) hcr⟩,
          fun h => by simp at h⟩
  next hnc => exact absurd hc hnc

theorem epoch_stepNode_honest {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h6 : RoundsRetirementOk st.nodes)
    (h7 : FlagsAreProposals st)
    (h8 : match tr.base with
      | .local_ _ ctx _ => HeldProofsOk pcall0 codec st ctx.checks
      | .global _ => True)
    (h9 : RetireOkAt st tr) :
    match tr.base with
    | .local_ dest ctx l =>
      ∃ (h : Dafny.IMap.Mem st.extra e)
        (hn : Dafny.IMap.Mem st.nodes[dest]!.get! e),
        let evt := EnumeratedNetwork.transitionEvent crypto tr.base
        let x := Dafny.IMap.get st.extra e h
        let n := Dafny.IMap.get st.nodes[dest]!.get! e hn
        let n' := epochNodeNext pcall0 cparams crypto codec st tr qy dest n e h
        let priv := interpretPrivate st
        let checks := ctx.checks
        let msgE : Prop := match l with
          | .message _ _ msg _ =>
            (match codec.dec msg with | some m => m.1 = e | none => False)
          | _ => False
        let propE : Prop := (match l with | .interrupt => True | _ => False) ∧
          (match ctx.interrupt
              () with | .propose _ _ => True | .noop => False) ∧
          e = ctx.epoch
        let crtE : Prop := msgE ∧
          (match evt with
           | .message msg sigs =>
               (commitOf pcall0 codec checks priv dest msg sigs).isSome = true
           | _ => False)
        let ret := RetiresAt st codec tr qy e
        (ret → n'.vproof.isNone = true ∧ n'.pcert.isNone = true ∧
          n'.ccert.isNone = true ∧ n'.precv.isNone = true ∧ n'.cvote = n.cvote ∧
          (n'.retired = true ↔ n.retired = true ∨ n.cvote.isSome = true ∨
            (RoundLeaderOk st e ∧
              dest = AbstractSlotMultiview.leader (interpretParams st)
                st.nodes.length e ∧
              x.send.isSome = true) ∨
            (tr.abs e).retired = true)) ∧
        (¬ ret → n'.retired = n.retired) ∧
        (n.pcert.isSome = true ∧ ¬ ret → n'.pcert = n.pcert) ∧
        (n'.pcert.isSome = true ∧ n.pcert.isNone = true →
          msgE ∧ x.send.isSome = true ∧ n'.pcert.get!.2 = x.send.get!.1) ∧
        (¬ msgE ∧ ¬ ret → n'.pcert = n.pcert) ∧
        (¬ ret → n'.cvote = (if n.pcert.isNone = true ∧ n'.pcert.isSome = true ∧
           (!ctx.stop e) = true
           then some n'.pcert.get!.2 else n.cvote)) ∧
        (n.cvote.isSome = true → n'.cvote = n.cvote) ∧
        (¬ msgE → n'.cvote = n.cvote) ∧
        (n'.cvote.isSome = true ∧ n.cvote.isNone = true →
          msgE ∧ ctx.stop e = false ∧ x.send.isSome = true ∧
            n'.cvote.get! = x.send.get!.1) ∧
        (n'.pcert.isSome = true ∧ n.pcert.isNone = true →
          n'.vproof.isSome = true) ∧
        (crtE ∧ ¬ ret → n.ccert.isNone = true ∧ x.send.isSome = true ∧
            csend priv e = some x.send.get!.1 ∧
          n'.ccert.isSome = true ∧ n'.ccert.get!.2 = x.send.get!.1 ∧
            n'.vproof.isSome = true) ∧
        (¬ crtE ∧ ¬ ret → n'.ccert = n.ccert) ∧
        (n.vproof.isSome = true ∧ ¬ ret → n'.vproof = n.vproof) ∧
        (¬ msgE ∧ ¬ propE ∧ ¬ ret → n'.vproof = n.vproof) ∧
        (n'.vproof.isSome = true ∧ n.vproof.isNone = true →
          (msgE ∧ HeldProofOk pcall0 codec priv checks e n'.vproof.get!.1
              n'.vproof.get!.2.1) ∨
          (propE ∧
            (match ctx.interrupt () with
             | .propose val pay => n'.vproof = some (pay, val, none)
             | .noop => False))) ∧
        (n.precv.isSome = true ∧ ¬ ret → n'.precv = n.precv) ∧
        (n'.precv.isSome = true ∧ n.precv.isNone = true →
          HeldProofOk pcall0 codec priv checks e n'.precv.get!.2
            n'.precv.get!.1)
    | .global _ => True := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    have hd : HonestAt st dest := h3
    obtain ⟨q, rfl, habs, hcase⟩ :=
      epochTr_cases_a pcall0 cparams crypto codec st dest ctx l abs qy e h2 hd
    rcases hcase with ⟨hb, hnr⟩ | ⟨hb, hr⟩
    · have hn := h1.2.1 dest e hd
      refine ⟨h1.1 e, hn, ?_⟩
      have hn' : epochNodeNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ (some q) dest
          (Dafny.IMap.get st.nodes[dest]!.get! e hn) e (h1.1 e) =
          Dafny.IMap.get st.nodes[dest]!.get! e hn := by
        simp only [epochNodeNext, hb]
      dsimp only
      rw [hn']
      have hnret : ¬ RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ (some q) e :=
          fun h => hnr h.1
      refine ⟨fun h => absurd h hnret, fun _ => rfl, fun _ => rfl, fun h =>
        (is_some_is_none h).elim,
        fun _ => rfl, fun _ => ?_, fun _ => rfl, fun _ => rfl, fun h =>
          (is_some_is_none h).elim,
        fun h => (is_some_is_none h).elim, fun h =>
          (hnr (Or.inr (Or.inl h.1.1))).elim, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun h => (is_some_is_none h).elim, fun _ => rfl, fun h =>
          (is_some_is_none h).elim⟩
      split
      · rename_i h; exact (is_some_is_none ⟨h.2.1, h.1⟩).elim
      · rfl
    · obtain ⟨hn, hT, hreq, hdn, hgood, hRet⟩ :=
        epoch_reached_a pcall0 cparams crypto codec st dest
        ctx l abs q e h1 h2 hd h8 h9 hb habs hr
      refine ⟨h1.1 e, hn, ?_⟩
      have hn' : epochNodeNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ (some q) dest
          (Dafny.IMap.get st.nodes[dest]!.get! e hn) e (h1.1 e) =
          AbstractEphemeralBroadcast.nextNodeLocal
            (pcall0 (JoinProgram.codecAt codec e)) crypto
            (JoinProgram.codecAt codec e)
            (AbstractEphemeralBroadcast.proxy
              (SlotMultiviewImplementation.contextMap q ctx e).unseal_
              (pcall0 (JoinProgram.codecAt codec e)) crypto
                (epochSt st e (h1.1 e))
              (Dafny.IMap.get st.nodes[dest]!.get! e hn))
            ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e)
                l, abs e⟩ := by
        simp only [epochNodeNext, AbstractEphemeralBroadcast.nextNode,
            hT, ↓reduceIte]
      dsimp only
      rw [hn']
      have R := round_node_step pcall0 crypto (JoinProgram.codecAt codec e)
        (epochSt st e (h1.1 e))
        ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l, abs e⟩
        (Dafny.IMap.get st.nodes[dest]!.get! e hn) trivial
      have V :=
        round_viewProof_step (pcall0 (JoinProgram.codecAt codec e)) crypto
        (JoinProgram.codecAt codec e)
        (AbstractEphemeralBroadcast.proxy
          (SlotMultiviewImplementation.contextMap q ctx e).unseal_
          (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e (h1.1 e))
          (Dafny.IMap.get st.nodes[dest]!.get! e hn))
        ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l, abs e⟩
          trivial
      simp only at R V
      obtain ⟨⟨A1, A2⟩, B, C⟩ := R
      obtain ⟨hL, hLok, -⟩ := epoch_roundFacts_a st e h1
        (SlotMultiviewImplementation.contextMap q ctx e).unseal_
          (pcall0 (JoinProgram.codecAt codec e))
        crypto (Dafny.IMap.get st.nodes[dest]!.get! e hn)
      obtain ⟨hpm, hpe, hpc⟩ :=
        priv_unseal_matches pcall0 cparams crypto codec st dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx.checks e
          h1 (h2.2 q rfl)
      generalize AbstractEphemeralBroadcast.nextNodeLocal
        (pcall0 (JoinProgram.codecAt codec e)) crypto
        (JoinProgram.codecAt codec e)
        (AbstractEphemeralBroadcast.proxy
          (SlotMultiviewImplementation.contextMap q ctx e).unseal_
          (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e (h1.1 e))
          (Dafny.IMap.get st.nodes[dest]!.get! e hn))
        ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
            abs e⟩ = n' at A1 A2 B C ⊢
      by_cases hret : RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ (some q) e
      · obtain ⟨a1, a2⟩ := A1 (hRet.2 hret)
        obtain ⟨b1, b2, b3, b4⟩ := B (hRet.2 hret)
        refine ⟨fun _ => ⟨a1, b1, b2, a2, b3, ?_⟩, fun h => absurd hret h,
          fun h => absurd hret h.2,
          fun h => ?_, fun h => absurd hret h.2, fun h => absurd hret h,
            fun _ => b3, fun _ => b3,
          fun h => ?_, fun h => ?_, fun h => absurd hret h.2, fun h =>
            absurd hret h.2,
          fun h => absurd hret h.2, fun h => absurd hret h.2.2, fun h => ?_,
          fun h => absurd hret h.2, fun h => ?_⟩
        · rw [b4, hLok, hL]
          constructor
          · rintro (h | h | ⟨h, h', h''⟩ | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl ⟨h, h', h''⟩))
            · exact Or.inr (Or.inr (Or.inr h))
          · rintro (h | h | ⟨h, h', h''⟩ | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl ⟨h, h', h''⟩))
            · exact Or.inr (Or.inr (Or.inr h))
        · exact (is_some_is_none ⟨h.1, b1⟩).elim
        · rw [b3] at h; exact (is_some_is_none h).elim
        · exact (is_some_is_none ⟨h.1, b1⟩).elim
        · exact (is_some_is_none ⟨h.1, a1⟩).elim
        · exact (is_some_is_none ⟨h.1, a2⟩).elim
      · have hnr' :
            ¬ AbstractEphemeralBroadcast.Retiring (epochSt st e (h1.1 e)).time
            (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
              abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce) :=
                fun h => hret (hRet.1 h)
        obtain ⟨a1, a2, a3⟩ := A2 hnr'
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := C hnr'
        obtain ⟨v1, v2, v3, -⟩ := V
        generalize AbstractEphemeralBroadcast.nextNodeViewProof
          (pcall0 (JoinProgram.codecAt codec e))
          crypto (JoinProgram.codecAt codec e)
          (AbstractEphemeralBroadcast.proxy
            (SlotMultiviewImplementation.contextMap q ctx e).unseal_
            (pcall0 (JoinProgram.codecAt codec e)) crypto
              (epochSt st e (h1.1 e))
            (Dafny.IMap.get st.nodes[dest]!.get! e hn))
          ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
              abs e⟩ = v' at a1 v1 v2 v3
        subst a1
        have hcvi := h6 dest e hd hn
        have hrok : (Dafny.IMap.get st.nodes[dest]!.get! e hn).retired = true →
            ctx.retire = true := hgood.2.2
        have hcvk :
            n'.pcert = (Dafny.IMap.get st.nodes[dest]!.get! e hn).pcert →
            n'.cvote = (Dafny.IMap.get st.nodes[dest]!.get! e hn).cvote := by
          intro hp; rw [c2]; split
          · rename_i h; rw [hp] at h; exact (is_some_is_none ⟨h.2.1, h.1⟩).elim
          · rfl
        have hheld : ∀ pf v,
            (((SlotMultiviewImplementation.contextMap q ctx e).unseal_ pf
            ()).isSome
            = true ∧
              ((SlotMultiviewImplementation.contextMap q ctx e).unseal_ pf
                ()).get!.1 = v) →
            HeldProofOk pcall0 codec (interpretPrivate st)
              ctx.checks e pf v := by
          intro pf v h; simp only [HeldProofOk, hpm]; exact h
        cases l with
        | timeout t =>
          simp only [EnumeratedNetwork.transitionEvent] at c4 c5 c6 v3
          refine ⟨fun h => absurd h hret, fun _ => c1, fun h => c3 h.1,
            fun h => (c4 h).1.elim,
            fun _ => (c5 id).1, fun _ => c2, fun _ => hcvk (c5 id).1, fun _ =>
              hcvk (c5 id).1,
            fun h => ?_, fun h => (c4 h).1.elim, fun h => (h.1.1 : False).elim,
            fun _ => c8 (c5 id).2, fun h => v1 h.1, fun _ =>
              v2 trivial, fun h => ?_,
            fun h => a2 h.1, fun h => hheld _ _ (a3 h)⟩
          · rw [hcvk (c5 id).1] at h; exact (is_some_is_none h).elim
          · rcases v3 h with ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ <;> exact hf.elim
        | message c s msg presigs =>
          simp only [EnumeratedNetwork.transitionEvent] at c4 c5 c6 c7 c8 v3 ⊢
          have hmsgE :
              (match codec.dec msg with | some m => m.1 = e | none => False) :=
              by
            rcases hr with h | h | ⟨-, h, -⟩
            · exact h.elim
            · exact h
            · exact h.elim
          obtain ⟨m, hdec, hm⟩ : ∃ m, codec.dec msg = some m ∧ m.1 = e := by
            revert hmsgE; cases codec.dec msg with
            | none => exact False.elim
            | some m => exact fun h => ⟨m, rfl, h⟩
          have hnret :
              (Dafny.IMap.get st.nodes[dest]!.get! e hn).retired = false := by
            cases hrt : (Dafny.IMap.get st.nodes[dest]!.get! e hn).retired
            · rfl
            · exact (hnr' ⟨hrok hrt, trivial⟩).elim
          have hcvi' := hcvi (by rw [hnret]; exact Bool.false_ne_true)
          obtain ⟨_, -, -, hqv⟩ :=
            epoch_query pcall0 cparams crypto codec st dest
            (EnumeratedNetwork.transitionEvent crypto
                (.local_ dest ctx (.message c s msg presigs))) q e h1
            (h2.2 q rfl)
          have hco := commitOf_is_some_iff pcall0 codec ctx.checks st dest msg
            (EnumeratedNetwork.signMessages crypto presigs s) e m
            (SlotMultiviewImplementation.contextMap q ctx e).unseal_ hd
              hdec hm hpe hpc
            hqv.2.2.2.2.2.2.2.2.2.2.2.1 hqv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (h1.1 e)
              hn
          obtain ⟨_, hlen, -⟩ := epoch_nodes st e h1
          have hcrt :
              (commitOf pcall0 codec ctx.checks (interpretPrivate st) dest msg
              (EnumeratedNetwork.signMessages crypto presigs s)).isSome = true ↔
              AbstractEphemeralBroadcast.CommitReceiveTransitionOk
                (JoinProgram.codecAt codec e)
                (SlotMultiviewImplementation.contextMap q ctx e).unseal_
                (pcall0 (JoinProgram.codecAt codec e))
                (AbstractEphemeralBroadcast.proxy
                  (SlotMultiviewImplementation.contextMap q ctx e).unseal_
                  (pcall0 (JoinProgram.codecAt codec e)) crypto
                    (epochSt st e (h1.1 e))
                  (Dafny.IMap.get st.nodes[dest]!.get! e hn)).xz.csend
                (AbstractEphemeralBroadcast.proxy
                  (SlotMultiviewImplementation.contextMap q ctx e).unseal_
                  (pcall0 (JoinProgram.codecAt codec e)) crypto
                    (epochSt st e (h1.1 e))
                  (Dafny.IMap.get st.nodes[dest]!.get! e hn)).size
                (epochSt st e (h1.1 e)).extra.priv
                  (Dafny.IMap.get st.nodes[dest]!.get! e hn) dest
                (Runtime.Event.message msg
                    (EnumeratedNetwork.signMessages crypto presigs s)) := by
            have h' := hco.1
            simp only [AbstractEphemeralBroadcast.proxy_old,
                AbstractEphemeralBroadcast.summarize, hlen]
            exact h'
          refine
            ⟨fun h => absurd h hret, fun _ => c1, fun h => c3 h.1, fun h => ?_,
            fun h => absurd hmsgE h.1, fun _ => c2, fun h => ?_, fun h =>
              absurd hmsgE h,
            fun h => ?_, fun h => ?_, fun h => ?_, fun h =>
              c8 (fun hc => h.1 ⟨hmsgE, hcrt.2 hc⟩),
            fun h => v1 h.1, fun h => absurd hmsgE h.1, fun h =>
              ?_, fun h => a2 h.1,
            fun h => hheld _ _ (a3 h)⟩
          · obtain ⟨-, hs, -, hv⟩ := c4 h
            exact ⟨hmsgE, hs, hv⟩
          · rw [c2]; split
            next hc =>
              have h0 := Option.isNone_iff_eq_none.1 hc.1
              have h1 := hcvi' h; rw [h0, Option.map_none] at h1
              rw [h1] at h; cases h
            · rfl
          · rw [c2] at h ⊢
            split at h
            next hc =>
              rw [ite_eq_left hc]
              obtain ⟨-, hs, -, hv⟩ := c4 ⟨hc.2.1, hc.1⟩
              refine ⟨hmsgE, ?_, hs, by simp only [Option.get!_some]; exact hv⟩
              have hf := hc.2.2
              simp only [SlotMultiviewImplementation.contextMap,
                         SlotMultiviewImplementation.stopImpl]
                at hf
              revert hf; cases ctx.stop e <;> simp
            · exact (is_some_is_none h).elim
          · exact (c4 h).2.2.1
          · obtain ⟨⟨-, hc⟩, -⟩ := h
            have hcr := hco.1.1 hc
            have hcr' := hcrt.1 hc
            obtain ⟨d1, -, d3, d4⟩ := c6 hcr'
            obtain ⟨p1, p2⟩ := csend_is_proposal st e (h1.1 e) h7 d3
            obtain ⟨e1, e2⟩ := c7 ⟨hcr', p1⟩
            exact ⟨d1, p1, p2, e1, e2, d4⟩
          · rcases v3 h with ⟨-, hu⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
            · exact Or.inl ⟨hmsgE, hheld _ _ ⟨hu.1, hu.2.symm⟩⟩
            · exact hf.elim
            · exact hf.elim
        | interrupt =>
          simp only [EnumeratedNetwork.transitionEvent] at c4 c5 c6 v3
          obtain ⟨hp, he⟩ : (match ctx.interrupt
              () with | .propose _ _ => True | .noop => False) ∧
              e = ctx.epoch := by
            rcases hr with h | h | ⟨-, -, hp, he⟩
            · exact h.elim
            · exact h.elim
            · exact ⟨hp, he⟩
          refine ⟨fun h => absurd h hret, fun _ => c1, fun h => c3 h.1,
            fun h => (c4 h).1.elim,
            fun _ => (c5 id).1, fun _ => c2, fun _ => hcvk (c5 id).1, fun _ =>
              hcvk (c5 id).1,
            fun h => ?_, fun h => (c4 h).1.elim, fun h => (h.1.1 : False).elim,
            fun _ => c8 (c5 id).2, fun h => v1 h.1, fun h =>
              (h.2.1 ⟨trivial, hp, he⟩).elim,
            fun h => ?_, fun h => a2 h.1, fun h => hheld _ _ (a3 h)⟩
          · rw [hcvk (c5 id).1] at h; exact (is_some_is_none h).elim
          · rcases v3 h with ⟨hf, -⟩ | ⟨-, hi⟩ | ⟨-, hi⟩
            · exact hf.elim
            · right
              refine ⟨⟨trivial, hp, he⟩, ?_⟩
              simp only [SlotMultiviewImplementation.contextMap,
                SlotMultiviewImplementation.interruptImpl, he, ↓reduceIte] at hi
              revert hp hi
              cases ctx.interrupt () with
              | propose val pay => intro _ hi; exact hi
              | noop => intro hp; exact hp.elim
            · simp only [SlotMultiviewImplementation.contextMap,
                SlotMultiviewImplementation.interruptImpl, he, ↓reduceIte] at hi
              revert hi
              cases ctx.interrupt () <;> simp

theorem stepNode_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (e : Nat) (h1 : InvarAt st)
    (h2 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h3 : HonestAt st id) :
    ∃ (h : Dafny.IMap.Mem st.extra e)
      (hn : Dafny.IMap.Mem st.nodes[id]!.get! e),
      let st' := simNext pcall0 cparams crypto codec st tr qy
      HonestAt st' id ∧
      ∃ hn' : Dafny.IMap.Mem st'.nodes[id]!.get! e,
        Dafny.IMap.get st'.nodes[id]!.get! e hn' =
          epochNodeNext pcall0 cparams crypto codec st tr qy id
            (Dafny.IMap.get st.nodes[id]!.get! e hn) e h := by
  have he := h1.1 e
  have hn := h1.2.1 id e h3
  obtain ⟨k1, k2, k3, k4⟩ :=
      stepNode_key pcall0 cparams crypto codec st tr qy id e h2 h3
  refine ⟨he, hn, ⟨k1 ▸ h3.1, k2⟩, k3.2 ⟨he, hn⟩, ?_⟩
  rw [← k4 he hn, Dafny.IMap.get_eq_get!]

theorem epochTr_cases {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr) :
    match tr.base with
    | .local_ dest ctx l =>
      ∃ q, qy = some q ∧
      let msgE : Prop := match l with
        | .message _ _ msg _ =>
          (match codec.dec msg with | some m => m.1 = e | none => False)
        | _ => False
      let propE : Prop := (match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .propose _ _ => True | .noop => False) ∧
        e = ctx.epoch
      let tmo : Prop := match l with | .timeout _ => True | _ => False
      ((epochTr pcall0 cparams crypto codec st tr qy e).base = .global .noop ∧
          ¬ msgE ∧ ¬ propE ∧ ¬ tmo) ∨
      ((epochTr pcall0 cparams crypto codec st tr qy e).base =
          .local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l ∧
            (msgE ∨ propE ∨ tmo))
    | .global _ => True := by
  have hsh := epochTr_shape pcall0 cparams crypto codec st tr qy e h2
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    have hd : HonestAt st dest := h3
    have hq : qy.isSome = true :=
        (show qy.isSome = true ↔ HonestAt st dest from h2).2 hd
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 hq
    refine ⟨q, rfl, ?_⟩
    simp only at hsh
    have hb := hsh.2.2
    have hctx : epochCtxAt (M := M) pcall0 cparams crypto codec
        ⟨.local_ dest ctx l, abs⟩ (some q) e =
        SlotMultiviewImplementation.contextMap q ctx e := rfl
    simp only [epochBaseAt, hctx] at hb
    cases l with
    | timeout time => exact Or.inr ⟨hb, Or.inr (Or.inr trivial)⟩
    | message created src msg presigs =>
      simp only
      cases hdec : codec.dec msg with
      | none =>
        simp only [hdec] at hb
        exact Or.inl ⟨hb, id, fun h => h.1, id⟩
      | some m =>
        simp only [hdec] at hb
        by_cases hm : m.1 = e
        · simp only [hm, ↓reduceIte] at hb
          exact Or.inr ⟨hb, Or.inl hm⟩
        · simp only [hm, ↓reduceIte] at hb
          exact Or.inl ⟨hb, hm, fun h => h.1, id⟩
    | interrupt =>
      simp only at hb ⊢
      split_ifs at hb with hc
      · exact Or.inr ⟨hb, Or.inr (Or.inl ⟨trivial, hc.2⟩)⟩
      · exact Or.inl ⟨hb, id, fun h => hc ⟨rfl, h.2⟩, id⟩

theorem node_map_next_early {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarAt st)
    (h2 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h3 : HonestAt st id) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    HonestAt st' id ∧
    (∀ e : Nat, Dafny.IMap.Mem st'.nodes[id]!.get! e ∧
      Dafny.IMap.Mem st.nodes[id]!.get! e ∧ Dafny.IMap.Mem st.extra e) ∧
    (∀ (e : Nat) (he : Dafny.IMap.Mem st.extra e),
      (st'.nodes[id]!.get! e).get! =
        epochNodeNext pcall0 cparams crypto codec st tr qy id
          (st.nodes[id]!.get! e).get! e he) := by
  have k := stepNode_key pcall0 cparams crypto codec st tr qy id 0 h2 h3
  refine ⟨⟨k.1 ▸ h3.1, k.2.1⟩, fun e => ?_, fun e he => ?_⟩
  · obtain ⟨-, -, k3, -⟩ :=
        stepNode_key pcall0 cparams crypto codec st tr qy id e h2 h3
    have he := h1.1 e
    have hn := h1.2.1 id e h3
    exact ⟨k3.2 ⟨he, hn⟩, hn, he⟩
  · obtain ⟨-, -, -, k4⟩ :=
        stepNode_key pcall0 cparams crypto codec st tr qy id e h2 h3
    have hn := h1.2.1 id e h3
    rw [k4 he hn, Dafny.IMap.get_eq_get!]

theorem mem_flagsOf (node : Node) (e : Nat)
    (v : ViewValue) : (e, v) ∈ flagsOf node ↔
      Dafny.IMap.Mem node e ∧ (node e).get!.cvote = some v := by
  constructor
  · rintro ⟨h, h'⟩
    rw [Dafny.IMap.get_eq_get!] at h'
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rw [Dafny.IMap.get_eq_get!]
    exact h'

theorem nextFlags_is {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy)
    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : HonestAt st id)
    (h5 :
      (match tr.base with | .local_ dest _ _ => id =
                           dest | .global _ => False) →
      StepGood pcall0 cparams crypto codec st tr qy) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    HonestAt st' id ∧
    AbstractSlotMultiview.nextFlags (aTr pcall0 cparams crypto codec st tr qy)
        id (interpretNodeAt st.nodes[id]!.get!) =
      flagsOf st'.nodes[id]!.get! := by
  obtain ⟨hon', hmem, hget⟩ :=
      node_map_next_early pcall0 cparams crypto codec st tr qy id h1 h3 h4
  refine ⟨hon', ?_⟩
  have hpc : ∀ e,
      ((simNext pcall0 cparams crypto codec st tr qy).nodes[id]!.get!
      e).get!.cvote =
      (epochNodeNext pcall0 cparams crypto codec st tr qy id
        (st.nodes[id]!.get! e).get! e
        (h1.1 e)).cvote := fun e => by rw [hget e (h1.1 e)]
  have hsame : (∀ e,
      ((simNext pcall0 cparams crypto codec st tr qy).nodes[id]!.get!
      e).get!.cvote = (st.nodes[id]!.get! e).get!.cvote) →
      flagsOf (simNext pcall0 cparams crypto codec st tr qy).nodes[id]!.get! =
        flagsOf st.nodes[id]!.get! := by
    intro hp
    ext ⟨e, v⟩
    rw [mem_flagsOf, mem_flagsOf, hp e]
    exact ⟨fun h => ⟨(hmem e).2.1, h.2⟩, fun h => ⟨(hmem e).1, h.2⟩⟩
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    by_cases hid : id = dest
    · subst hid
      obtain ⟨g1, g2, g5, g6, g7, g8⟩ := h5 rfl
      have hpe := fun e => epoch_stepNode_honest pcall0 cparams crypto codec st
        ⟨.local_ id ctx l, abs⟩ qy e h1 g1 g2 g6 g5 g7 g8
      have hpe' : ∀ e, let n := (st.nodes[id]!.get! e).get!
          let n' := ((simNext pcall0 cparams crypto codec st
                        ⟨.local_ id ctx l, abs⟩ qy).nodes[id]!.get! e).get!
          let msgE : Prop := match (generalizing := false) l with
            | .message _ _ msg _ =>
              (match codec.dec msg with | some m => m.1 = e | none => False)
            | _ => False
          (n.cvote.isSome = true → n'.cvote = n.cvote) ∧
          (¬ msgE → n'.cvote = n.cvote) ∧
          (n'.cvote.isSome = true ∧ n.cvote.isNone = true →
              ctx.stop e = false) := by
        intro e
        obtain ⟨he, hn, -, -, -, -, -, -, p6, p7, p8, -⟩ := hpe e
        dsimp only
        rw [hpc e, ← Dafny.IMap.get_eq_get! _ _ hn]
        exact ⟨p6, p7, fun h => (p8 h).2.1⟩
      cases l with
      | message created src msg presigs =>
        simp only [AbstractSlotMultiview.nextFlags, aTr, interpretTransition,
          destFlags, hon', ↓reduceIte, interpretNodeAt]
        ext ⟨e, v⟩
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        rw [mem_flagsOf, mem_flagsOf]
        obtain ⟨q1, -, q2⟩ := hpe' e
        constructor
        · rintro (⟨hm, hs⟩ | ⟨⟨hm, hs⟩, -⟩)
          · exact ⟨(hmem e).1, by rw [q1 (by rw [hs]; rfl)]; exact hs⟩
          · exact ⟨hm, hs⟩
        · rintro ⟨hm, hs⟩
          by_cases hn : ((st.nodes[id]!.get! e).get!).cvote.isSome = true
          · left
            rw [q1 hn] at hs
            exact ⟨(hmem e).2.1, hs⟩
          · right
            refine ⟨⟨hm, hs⟩, ?_⟩
            have := q2 ⟨by rw [hs]; rfl, by simpa using hn⟩
            simp [this]
      | timeout time =>
        simp only [AbstractSlotMultiview.nextFlags, interpretNodeAt, aTr]
        refine (hsame fun e => ?_).symm
        exact (hpe' e).2.1 (fun h => h)
      | interrupt =>
        simp only [AbstractSlotMultiview.nextFlags, interpretNodeAt, aTr]
        refine (hsame fun e => ?_).symm
        exact (hpe' e).2.1 (fun h => h)
    · have hon : ∀ e,
          ((simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          qy).nodes[id]!.get!
          e).get!.cvote = (st.nodes[id]!.get! e).get!.cvote := by
        intro e
        obtain ⟨he, hn, ho⟩ :=
          epoch_step_other_node pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy id e h1 h2 h4 hid
        rw [hpc e, ← Dafny.IMap.get_eq_get! _ _ hn]
        rw [ho]
      have := (hsame hon).symm
      cases l <;>
          simpa [AbstractSlotMultiview.nextFlags, interpretNodeAt, aTr, hid]
          using this

theorem flaggedAfter_is {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (w : Nat)
    (x : ViewValue) (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy)
    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : StepGood pcall0 cparams crypto codec st tr qy) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    AbstractSlotMultiview.flaggedAfter (aState codec st)
        (aTr pcall0 cparams crypto codec st tr qy) w x =
      childFlagPart st'.nodes w x := by
  obtain ⟨-, s2, s3, -⟩ := step_nodes_shape pcall0 cparams crypto codec st tr qy
  obtain ⟨-, -, -, -, a3, a4⟩ := ast_facts codec st
  simp only at s2 s3 a3 a4 ⊢
  apply List.ext_getElem
  · simp [AbstractSlotMultiview.flaggedAfter, childFlagPart, aState, a3, s2]
  · intro i hi1 hi2
    have hi : i < st.nodes.length := by
      simpa [AbstractSlotMultiview.flaggedAfter, aState, a3] using hi1
    have hia :
        i < (aState codec st).nodes.length := by simpa [aState, a3] using hi
    have hi' :
        i < (simNext pcall0 cparams crypto codec st tr qy).nodes.length := by
      rw [s2]; exact hi
    simp only [AbstractSlotMultiview.flaggedAfter, childFlagPart,
      Dafny.Seq.getElem_gen, Fin.getElem_fin]
    have ha := a4 i hi
    have hs' := s3 i hi
    have e1 : ∀ h : i < (aState codec st).nodes.length,
        (aState codec st).nodes[i] = (aState codec st).nodes[i]! :=
          fun h => (getElem!_pos _ i h).symm
    have e2 : ∀ h :
        i < (simNext pcall0 cparams crypto codec st tr qy).nodes.length,
        (simNext pcall0 cparams crypto codec st tr qy).nodes[i] =
          (simNext pcall0 cparams crypto codec st tr qy).nodes[i]! :=
      fun h => (getElem!_pos _ i h).symm
    simp only [e1, e2]
    simp only [aState]
    simp only [ha, hs']
    cases hs : st.nodes[i]!.isSome
    · simp
    · simp only [↓reduceIte, Option.isSome_some, Bool.true_and,
          Option.get!_some]
      have hn := (nextFlags_is pcall0 cparams crypto codec st tr qy i
        h1 h2 h3 ⟨hi, hs⟩ (fun _ => h4)).2
      rw [hn]

theorem gen_ext {α : Type} (n m : Nat) (f : Fin n → α)
    (g : Fin m → α) (h : n = m)
    (hfg : ∀ (i : Nat) (hi : i < n) (hj : i < m), f ⟨i, hi⟩ = g ⟨i, hj⟩) :
    Dafny.Seq.gen n f = Dafny.Seq.gen m g := by
  subst h
  simp only [Dafny.Seq.gen]
  congr 1
  funext i
  exact hfg i.1 i.2 i.2

theorem csend_majority {P : Type} (st : State P) (w : Nat) (x : ViewValue)
    (h1 : InvarAt st) (h2 : csend (interpretPrivate st) w = some x) :
    Quorum.majority (Partition.count (AbstractEphemeralBroadcast.seqHonest
            (nodesAt (interpretPrivate st) w)))
        (Partition.count (childFlagPart st.nodes w x)) = true ∧
    AbstractEphemeralBroadcast.seqHonest (nodesAt (interpretPrivate st) w) =
      AbstractSlotMultiview.seqHonest st.nodes := by
  obtain ⟨hw, hlen, hnodes⟩ := epoch_nodes st w h1
  have hN : nodesAt (interpretPrivate st) w = (epochSt st w hw).nodes := rfl
  rw [hN]
  have h2' :
      AbstractEphemeralBroadcast.computeCommitSend (epochSt st w hw).nodes =
      some x := h2
  have hent : ∀ i, i < st.nodes.length →
      (epochSt st w hw).nodes[i]!.isSome = st.nodes[i]!.isSome ∧
      ((epochSt st w hw).nodes[i]!.isSome = true →
        (epochSt st w hw).nodes[i]!.get! = (st.nodes[i]!.get! w).get! ∧
        Dafny.IMap.Mem st.nodes[i]!.get! w) := by
    intro i hi
    have := hnodes i hi
    split at this
    next hs =>
      obtain ⟨hn, he⟩ := this
      rw [he, hs]
      exact
          ⟨rfl, fun _ => ⟨by rw [Option.get!_some, Dafny.IMap.get_eq_get!], hn⟩⟩
    next hs =>
      rw [this]
      simp only [Option.isSome_none, Bool.false_eq_true,
          false_implies, and_true]
      cases h : st.nodes[i]!.isSome
      · rfl
      · exact absurd h hs
  refine ⟨?_, ?_⟩
  · rw [AbstractEphemeralBroadcast.computeCommitSend_eq] at h2'
    simp only at h2'
    split at h2'
    next hc =>
      obtain ⟨hidl, his⟩ := hc
      set nodes := (epochSt st w hw).nodes with hnodes_def
      set sends := AbstractEphemeralBroadcast.nodesCommitSends nodes with hsends
      set hm := SpecLibrary.honestMajorities
        (Partition.count (AbstractEphemeralBroadcast.seqHonest nodes))
          sends with hhm
      set id := SeqUtil.find hm with hid
      have hslen : sends.length = nodes.length := by
        simp [hsends, AbstractEphemeralBroadcast.nodesCommitSends]
      have hmlen : hm.length = nodes.length := by
        simp [hhm, SpecLibrary.honestMajorities, hslen]
      have hmid : hm[id]'(by omega) = true :=
          (SeqUtil.find_spec hm).2 (by omega)
      have hsid : sends[id]! = some x := by
        rw [hsends, nodesCommitSends_at nodes id hidl]
        simp only [his, ↓reduceIte]
        exact h2'
      have hmaj : Quorum.majority
          (Partition.count (AbstractEphemeralBroadcast.seqHonest nodes))
          (Partition.count (SpecLibrary.seqMatch sends (some x))) = true := by
        simp only [hhm, SpecLibrary.honestMajorities, Dafny.Seq.getElem_gen,
          Fin.getElem_fin, Bool.and_eq_true] at hmid
        rw [← hsid, getElem!_pos sends id (by omega)]
        exact hmid.2
      have heq : SpecLibrary.seqMatch sends (some x) =
          childFlagPart st.nodes w x := by
        unfold SpecLibrary.seqMatch childFlagPart
        apply gen_ext
        · rw [hslen, hnodes_def, hlen]
        · intro i hi hj
          simp only [Fin.getElem_fin]
          have g1 : sends[i] = sends[i]! := (getElem!_pos sends i hi).symm
          have g2 : st.nodes[i] = st.nodes[i]! :=
              (getElem!_pos st.nodes i hj).symm
          simp only [g1, g2]
          rw [hsends, nodesCommitSends_at nodes i (by omega)]
          obtain ⟨e1, e2⟩ := hent i hj
          rw [e1]
          cases hs : st.nodes[i]!.isSome
          · simp
          · obtain ⟨e3, hmem⟩ := e2 (by rw [e1, hs])
            rw [e3]
            simp only [Bool.true_and, mem_flagsOf, hmem, true_and, ↓reduceIte]
      rw [← heq]
      exact hmaj
    · simp at h2'
  · unfold AbstractEphemeralBroadcast.seqHonest AbstractSlotMultiview.seqHonest
        EnumeratedNetwork.honestNodes
    simp only [Dafny.Seq.map_isSome_eq_gen]
    apply gen_ext _ _ _ _ hlen
    intro i hi hj
    simp only [Fin.getElem_fin]
    rw [← getElem!_pos _ i hi, ← getElem!_pos st.nodes i hj]
    exact (hent i hj).1

theorem seqHonest_eq_slot {T U : Type} (a : List (Option T))
    (b : List (Option U)) (hl : a.length = b.length)
    (h : ∀ i, i < a.length → a[i]!.isSome = b[i]!.isSome) :
    AbstractSlotMultiview.seqHonest a = AbstractSlotMultiview.seqHonest b := by
  unfold AbstractSlotMultiview.seqHonest EnumeratedNetwork.honestNodes
  simp only [Dafny.Seq.map_isSome_eq_gen]
  apply gen_ext _ _ _ _ hl
  intro i hi hj
  simp only [Fin.getElem_fin]
  rw [← getElem!_pos a i hi, ← getElem!_pos b i hj]
  exact h i hi

theorem flaggedAfter_majority {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (w : Nat)
    (x : ViewValue) (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy)
    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : StepGood pcall0 cparams crypto codec st tr qy)
    (h5 : csend
        (interpretPrivate (simNext pcall0 cparams crypto codec st tr qy)) w =
        some x) :
    let ast := aState codec st
    Quorum.majority
      (Partition.count (AbstractSlotMultiview.seqHonest ast.nodes))
      (Partition.count (AbstractSlotMultiview.flaggedAfter ast
        (aTr pcall0 cparams crypto codec st tr qy) w x)) = true := by
  have hinv' := step_invar pcall0 cparams crypto codec st tr qy h1 h2
  obtain ⟨m1, m2⟩ := csend_majority _ w x hinv' h5
  intro ast
  rw [flaggedAfter_is pcall0 cparams crypto codec st tr qy w x h1 h2 h3 h4]
  obtain ⟨-, s2, s3, -⟩ := step_nodes_shape pcall0 cparams crypto codec st tr qy
  obtain ⟨-, -, -, -, a3, a4⟩ := ast_facts codec st
  have hh : AbstractSlotMultiview.seqHonest (aState codec st).nodes =
      AbstractSlotMultiview.seqHonest
        (simNext pcall0 cparams crypto codec st tr qy).nodes := by
    apply seqHonest_eq_slot
    · simp [aState, a3, s2]
    · intro i hi
      have hi0 : i < st.nodes.length := by simpa [aState, a3] using hi
      rw
        [show aState codec st = ProofBuilder.semiInterpretStateExtra
          codec interpretExtra
        interpretNode st from rfl, a4 i hi0, s3 i hi0]
      cases st.nodes[i]!.isSome <;> rfl
  rw [hh, ← m2]
  exact m1

theorem context_merge_post {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : PI st)
    (h5 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    match tr.base with
    | .local_ _ ctx _ =>
      ValidContextMergePost (interpretPrivateCall pcall0 codec)
        (interpretPrivate st)
        (interpretPrivate (simNext pcall0 cparams crypto codec st tr qy))
          ctx.checks
    | .global _ => True := by
  have hg :=
      good_step_is_early pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 h5
  have hqm : QueryMatchesDest st tr qy := by
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => trivial
    | local_ dest ctx l => exact h2.1.symm
  have hm := fun w x hl => flaggedAfter_majority pcall0 cparams crypto codec
    st tr qy w x h1 hqm hl hg
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    have hmerge := h5.2.2.2.1
    intro w e pf hwe
    dsimp only
    rintro ⟨hc, hu⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hc
    have hmaj := hm w x trivial hx
    have := hmerge w e x pf hwe ⟨hmaj, hu⟩
    rw [hx]
    exact this

theorem query_matches_of_validity {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy) :
    QueryMatchesDest st tr qy := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l => exact h.1.symm

theorem epoch_nodes_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy)
    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    ∃ (he : Dafny.IMap.Mem st.extra e) (he' : Dafny.IMap.Mem st'.extra e),
      (epochSt st' e he').nodes.length = (epochSt st e he).nodes.length ∧
      (epochSt st e he).nodes.length = st.nodes.length ∧
      (∀ i, i < st.nodes.length → (epochSt st' e he').nodes[i]!.isSome =
          (epochSt st e he).nodes[i]!.isSome ∧
        (epochSt st e he).nodes[i]!.isSome = st.nodes[i]!.isSome) ∧
      (∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
        ∃ hn : Dafny.IMap.Mem st.nodes[i]!.get! e,
          (epochSt st e he).nodes[i]!.get! =
            Dafny.IMap.get st.nodes[i]!.get! e hn ∧
          (epochSt st' e he').nodes[i]!.get! =
            epochNodeNext pcall0 cparams crypto codec st tr qy i
              (Dafny.IMap.get st.nodes[i]!.get! e hn) e he) := by
  dsimp only
  have hinv' := step_invar pcall0 cparams crypto codec st tr qy h1 h2
  obtain ⟨he, hlen, hnodes⟩ := epoch_nodes st e h1
  obtain ⟨he', hlen', hnodes'⟩ := epoch_nodes _ e hinv'
  obtain ⟨-, s2, s3, -⟩ := step_nodes_shape pcall0 cparams crypto codec st tr qy
  refine
      ⟨he, he', by rw [hlen', hlen]; exact s2, hlen, fun i hi => ?_,
                    fun i hi hs => ?_⟩
  · have hi' :
        i < (simNext pcall0 cparams crypto codec st tr qy).nodes.length := by
      rw [s2]; exact hi
    have a := hnodes i hi
    have b := hnodes' i hi'
    have hss := s3 i hi
    split at a <;> split at b
    · obtain ⟨_, a⟩ := a; obtain ⟨_, b⟩ := b
      rw [a, b]; simp_all
    · rename_i h h'; exact absurd (hss ▸ h) h'
    · rename_i h h'; exact absurd (hss.symm ▸ h') h
    · rw [a, b]; simp_all
  · have hi' :
        i < (simNext pcall0 cparams crypto codec st tr qy).nodes.length := by
      rw [s2]; exact hi
    have a := hnodes i hi
    have b := hnodes' i hi'
    simp only [hs, ↓reduceIte, s3 i hi] at a b
    obtain ⟨hn, a⟩ := a
    obtain ⟨hn', b⟩ := b
    obtain ⟨_, _, hk⟩ :=
        stepNode_at pcall0 cparams crypto codec st tr qy i e h1 h3 ⟨hi, hs⟩
    obtain ⟨_, hn'', hk⟩ := hk
    refine ⟨hn, by rw [a]; rfl, ?_⟩
    rw [b, Option.get!_some, ← hk]

theorem csend_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : InvarAt st) (h2 : StepGood pcall0 cparams crypto codec st tr qy) :
    match tr.base with
    | .local_ _ _ l =>
      let st' := simNext pcall0 cparams crypto codec st tr qy
      let priv := interpretPrivate st
      let priv' := interpretPrivate st'
      let msgE : Prop := match l with
        | .message _ _ msg _ =>
          (match codec.dec msg with | some m => m.1 = e | none => False)
        | _ => False
      ((SlotMultiviewRestriction.csend priv e).isSome = true →
          SlotMultiviewRestriction.csend priv' e =
          SlotMultiviewRestriction.csend priv e) ∧
      (¬ msgE → SlotMultiviewRestriction.csend priv' e =
          SlotMultiviewRestriction.csend priv e)
    | .global _ => True := by
  obtain ⟨g1, g2, g5, g6, g7, g8⟩ := h2
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy g1
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    obtain ⟨he, he', l1, l2, l3, l4⟩ :=
      epoch_nodes_step pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy e h1 hqm trivial
    have hnode := epoch_stepNode_honest pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy e h1 g1 g2 g6 g5 g7 g8
    obtain ⟨_, _, hnode⟩ := hnode
    have hsome : ∀ i, i < (epochSt st e he).nodes.length →
        (epochSt
          (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)
          e he').nodes[i]!.isSome = (epochSt st e he).nodes[i]!.isSome :=
      fun i hi => (l3 i (l2 ▸ hi)).1
    refine ⟨fun hc => computeCommitSend_monotone _ _ l1 hsome
      (fun i ⟨hi, hs, hp⟩ => ?_) hc,
      fun hm => computeCommitSend_same _ _ l1 hsome (fun i ⟨hi, hs⟩ => ?_)⟩
    · have hi' : i < st.nodes.length := l2 ▸ hi
      obtain ⟨hn, a, b⟩ := l4 i hi' ((l3 i hi').2 ▸ hs)
      change ((epochSt st e he).nodes[i]!.get!).cvote.isSome = true at hp
      rw [a] at hp
      show ((epochSt
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) e
        he').nodes[i]!.get!).cvote = ((epochSt st e he).nodes[i]!.get!).cvote
      rw [a, b]
      by_cases hid : i = dest
      · subst hid
        exact hnode.2.2.2.2.2.2.1 hp
      · obtain ⟨_, _, ho⟩ :=
          epoch_step_other_node pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy i e h1 hqm ⟨hi', (l3 i hi').2 ▸ hs⟩ hid
        rw [ho]
    · have hi' : i < st.nodes.length := l2 ▸ hi
      obtain ⟨hn, a, b⟩ := l4 i hi' ((l3 i hi').2 ▸ hs)
      show ((epochSt
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) e
        he').nodes[i]!.get!).cvote = ((epochSt st e he).nodes[i]!.get!).cvote
      rw [a, b]
      by_cases hid : i = dest
      · subst hid
        exact hnode.2.2.2.2.2.2.2.1 hm
      · obtain ⟨_, _, ho⟩ :=
          epoch_step_other_node pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy i e h1 hqm ⟨hi', (l3 i hi').2 ▸ hs⟩ hid
        rw [ho]

theorem proposal_proof {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)

    (h4 : match tr.base with
      | .local_ _ ctx _ => HeldProofsOk pcall0 codec st ctx.checks
      | .global _ => True)
    (h7 : Dafny.IMap.Mem st.extra e)
    (h8 : (Dafny.IMap.get st.extra e h7).send.isSome = true) :
    match tr.base with
    | .local_ _ ctx _ =>
      ∃ pf : ViewProof,
        HeldProofOk pcall0 codec (interpretPrivate st) ctx.checks e pf
          (Dafny.IMap.get st.extra e h7).send.get!.1
    | .global _ => True := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l => exact (h4 e h7).2.1 h8

theorem step_extra_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (he : Dafny.IMap.Mem st.extra e) :
    ∃ he' : Dafny.IMap.Mem (simNext pcall0 cparams crypto codec st tr qy).extra
      e, Dafny.IMap.get (simNext pcall0 cparams crypto codec st tr qy).extra e
        he' = epochExtraNext pcall0 cparams crypto codec st tr qy e he := by
  obtain ⟨s1, -, s3⟩ := step_extra pcall0 cparams crypto codec st tr qy
  have hf : ¬ FrozenTick pcall0 cparams crypto codec st tr := by
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => exact h1.elim
    | local_ dest ctx l => simp [FrozenTick]
  have hx := s3 hf e he
  have he' :
      Dafny.IMap.Mem (simNext pcall0 cparams crypto codec st tr qy).extra e :=
    (s1 e).2 he
  refine ⟨he', ?_⟩
  have := Dafny.IMap.get_eq _ e he'
  rw [hx] at this
  exact (Option.some.inj this).symm

theorem flags_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : StepGood pcall0 cparams crypto codec st tr qy) :
    FlagsAreProposals (simNext pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨hqv, hd, hfp, hrr, hho, hro⟩ := h2
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy hqv
  obtain ⟨-, s2, s3, -⟩ := step_nodes_shape pcall0 cparams crypto codec st tr qy
  intro id e hon' he' hn'
  have hid : id < st.nodes.length := s2 ▸ hon'.1
  have hon : HonestAt st id := ⟨hid, (s3 id hid) ▸ hon'.2⟩
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact hd.elim
  | local_ dest ctx l =>
    have he := h1.1 e
    have hn := h1.2.1 id e hon
    obtain ⟨_, _, _, _, hk⟩ :=
      stepNode_at pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy id e h1 trivial hon
    obtain ⟨_, hx⟩ := step_extra_local pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy e trivial he
    obtain ⟨_, hxs⟩ := epoch_step_extra_honest pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy e h1 hqv hd hho hro
    obtain ⟨-, x3, -, x5, -, -, -⟩ := hxs
    have hfp0 := hfp id e hon he hn
    have fin : ∀ v, (Dafny.IMap.get st.extra e he).send.isSome = true →
        v = (Dafny.IMap.get st.extra e he).send.get!.1 →
        (SomeVotedAt st e ∨ ¬ RetiresAt st codec
            ⟨.local_ dest ctx l, abs⟩ qy e) →
        (epochExtraNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          qy e he).send.isSome = true ∧
        v =
          (epochExtraNext pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ qy e he).send.get!.1 := by
      intro v hs hv hor
      by_cases hl : RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e ∧
          dest = AbstractSlotMultiview.leader (interpretParams st)
            st.nodes.length e ∧
          RoundLeaderOk st e
      · rcases hor with hsv | hr
        · rw [x5 ⟨hl, hs, hsv⟩]; exact ⟨rfl, hv⟩
        · exact absurd hl.1 hr
      · rw [x3 ⟨hl, hs⟩]; exact ⟨hs, hv⟩
    rw [hk, hx]
    by_cases hdd : id = dest
    · subst hdd
      obtain ⟨_, _, hnode⟩ :=
        epoch_stepNode_honest pcall0 cparams crypto codec st
        ⟨.local_ id ctx l, abs⟩ qy e h1 hqv hd hrr hfp hho hro
      obtain ⟨E1, -, E3, E4, -, -, E7, -, E9, -⟩ := hnode
      refine ⟨fun hp' => ?_, fun hc' => ?_⟩
      · by_cases hp :
            (Dafny.IMap.get st.nodes[id]!.get! e hn).pcert.isSome = true
        · by_cases hr : RetiresAt st codec ⟨.local_ id ctx l, abs⟩ qy e
          · exact absurd hp' (by
              rw [Option.not_isSome_iff_eq_none]; exact
                  Option.isNone_iff_eq_none.1 (E1 hr).2.1)
          · rw [E3 ⟨hp, hr⟩]
            obtain ⟨s, sv⟩ := hfp0.1 hp
            exact fin _ s sv (Or.inl ⟨id, hon, hn, Or.inr hp⟩)
        · obtain ⟨-, s, sv⟩ := E4 ⟨hp', by simpa using hp⟩
          have hr : ¬ RetiresAt st codec ⟨.local_ id ctx l, abs⟩ qy e :=
              fun hr => absurd hp' (by
              rw [Option.not_isSome_iff_eq_none]; exact
                  Option.isNone_iff_eq_none.1 (E1 hr).2.1)
          exact fin _ s sv (Or.inr hr)
      · by_cases hc :
            (Dafny.IMap.get st.nodes[id]!.get! e hn).cvote.isSome = true
        · rw [E7 hc]
          obtain ⟨s, sv⟩ := hfp0.2 hc
          exact fin _ s sv (Or.inl ⟨id, hon, hn, Or.inl hc⟩)
        · obtain ⟨-, -, s, sv⟩ := E9 ⟨hc', by simpa using hc⟩
          have hr : ¬ RetiresAt st codec ⟨.local_ id ctx l, abs⟩ qy e :=
              fun hr => by
            have := (E1 hr).2.2.2.2.1; exact hc (this ▸ hc')
          exact fin _ s sv (Or.inr hr)
    · obtain ⟨_, _, ho⟩ := epoch_step_other_node pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy id e h1 hqm hon hdd
      rw [ho]
      refine ⟨fun hp => ?_, fun hc => ?_⟩
      · obtain ⟨s, sv⟩ := hfp0.1 hp
        exact fin _ s sv (Or.inl ⟨id, hon, hn, Or.inr hp⟩)
      · obtain ⟨s, sv⟩ := hfp0.2 hc
        exact fin _ s sv (Or.inl ⟨id, hon, hn, Or.inl hc⟩)

theorem em_imp {C X Y : Prop} (h1 : C → X) (h2 : ¬ C → Y) : X ∨ Y := by
  by_cases h : C
  · exact Or.inl (h1 h)
  · exact Or.inr (h2 h)

theorem commits_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : StepGood pcall0 cparams crypto codec st tr qy)
    (h3 : CommitsCertified st) :
    CommitsCertified (simNext pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨hqv, hd, hfp, hrr, hho, hro⟩ := h2
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy hqv
  obtain ⟨-, s2, s3, -⟩ := step_nodes_shape pcall0 cparams crypto codec st tr qy
  intro id e hon' hn' hc'
  have hid : id < st.nodes.length := s2 ▸ hon'.1
  have hon : HonestAt st id := ⟨hid, (s3 id hid) ▸ hon'.2⟩
  have hcs := csend_next pcall0 cparams crypto codec st tr qy e h1
    ⟨hqv, hd, hfp, hrr, hho, hro⟩
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact hd.elim
  | local_ dest ctx l =>
    have hn := h1.2.1 id e hon
    obtain ⟨_, _, _, _, hk⟩ :=
      stepNode_at pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy id e h1 trivial hon
    obtain ⟨c1, -⟩ := hcs
    have hcc := h3 id e hon hn
    rw [hk] at hc' ⊢
    by_cases hdd : id = dest
    · subst hdd
      obtain ⟨_, _, hnode⟩ :=
        epoch_stepNode_honest pcall0 cparams crypto codec st
        ⟨.local_ id ctx l, abs⟩ qy e h1 hqv hd hrr hfp hho hro
      obtain ⟨E1, -, -, -, -, -, -, -, -, -, E11, E12, -⟩ := hnode
      by_cases hr : RetiresAt st codec ⟨.local_ id ctx l, abs⟩ qy e
      · exact absurd hc' (by
          rw [Option.not_isSome_iff_eq_none]; exact Option.isNone_iff_eq_none.1
              (E1 hr).2.2.1)
      rcases em_imp (fun h => E11 ⟨h, hr⟩) (fun h => E12 ⟨h, hr⟩) with r | r
      · obtain ⟨-, -, r3, -, r5, -⟩ := r
        rw [r5, c1 (by rw [r3]; rfl), r3]
      · rw [r] at hc' ⊢
        have := hcc hc'
        rw [c1 (by rw [this]; rfl), this]
    · obtain ⟨_, _, ho⟩ := epoch_step_other_node pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy id e h1 hqm hon hdd
      rw [ho] at hc' ⊢
      have := hcc hc'
      rw [c1 (by rw [this]; rfl), this]

theorem csendsAgree_new {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (m : Nat)
    (w : Nat) (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : PI st)
    (h5 : StepGood pcall0 cparams crypto codec st tr qy)
    (h6 : match tr.base with
      | .local_ _ ctx _ =>
        ValidContextMergePost (interpretPrivateCall pcall0 codec)
          (interpretPrivate st)
          (interpretPrivate (simNext pcall0 cparams crypto codec st tr qy))
            ctx.checks
      | .global _ => True)
    (h7 : (csend (interpretPrivate st) m).isNone = true)
    (h8 :
        (csend (interpretPrivate (simNext pcall0 cparams crypto codec st tr qy))
        m).isSome = true)
    (h9 : (csend (interpretPrivate st) w).isSome = true) :
    csend (interpretPrivate (simNext pcall0 cparams crypto codec st tr qy)) m =
      csend (interpretPrivate st) w := by
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  have hsg := h5
  obtain ⟨-, -, hfl, hrr, hho, hro⟩ := h5
  have hinv' := step_invar pcall0 cparams crypto codec st tr qy h1 hqm
  have hfl' := flags_next pcall0 cparams crypto codec st tr qy h1 hsg
  obtain ⟨-, s2, s3, -⟩ := step_nodes_shape pcall0 cparams crypto codec st tr qy
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    have hm := h1.1 m
    obtain ⟨hm', hxm⟩ := step_extra_local pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy m trivial hm
    obtain ⟨y1, y2⟩ := csend_is_proposal _ m hm' hfl' h8
    obtain ⟨_, hxs⟩ := epoch_step_extra_honest pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy m h1 h2 h3 hho hro
    obtain ⟨-, x3, x4, -, -, -, -⟩ := hxs
    have hsm : (Dafny.IMap.get st.extra m hm).send.isSome = true := by
      obtain ⟨id, hid', hs', hn', hp1⟩ := csend_is_flag _ m h8
      have hid : id < st.nodes.length := s2 ▸ hid'
      have hon : HonestAt st id := ⟨hid, (s3 id hid) ▸ hs'⟩
      have hn := h1.2.1 id m hon
      obtain ⟨_, _, _, _, hk⟩ :=
        stepNode_at pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy id m h1 trivial hon
      have hp' : (Dafny.IMap.get
          (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          qy).nodes[id]!.get! m hn').cvote.isSome = true := by
        simp only [interpretPrivate] at hp1; rw [hp1]; exact h8
      rw [hk] at hp'
      have hfp := hfl id m hon hm hn
      by_cases hd : id = dest
      · subst hd
        obtain ⟨_, _, hnode⟩ :=
          epoch_stepNode_honest pcall0 cparams crypto codec st
          ⟨.local_ id ctx l, abs⟩ qy m h1 h2 h3 hrr hfl hho hro
        obtain ⟨-, -, -, -, -, -, -, -, E9, -⟩ := hnode
        by_cases hps :
            (Dafny.IMap.get st.nodes[id]!.get! m hn).cvote.isSome = true
        · exact (hfp.2 hps).1
        · exact (E9 ⟨hp', by simpa using hps⟩).2.2.1
      · obtain ⟨_, _, ho⟩ :=
          epoch_step_other_node pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy id m h1 hqm hon hd
        rw [ho] at hp'
        exact (hfp.2 hp').1
    have hY : csend (interpretPrivate
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy)) m = some (Dafny.IMap.get st.extra m hm).send.get!.1 := by
      rw [y2, hxm]
      by_cases hl : RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy m ∧
          dest = AbstractSlotMultiview.leader (interpretParams st)
            st.nodes.length m ∧
          RoundLeaderOk st m
      · have y1' := y1
        rw [hxm] at y1'
        rcases x4 hl with h | ⟨-, h⟩
        · exact absurd y1'
              (by rw [Option.not_isSome_iff_eq_none]; exact
                   Option.isNone_iff_eq_none.1 h)
        · rw [h]; rfl
      · rw [x3 ⟨hl, hsm⟩]
    obtain ⟨pf, hpf⟩ := proposal_proof pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy m hho hm hsm
    have hw := h1.1 w
    obtain ⟨x1, hX⟩ := csend_is_proposal st w hw hfl h9
    have hmw : m ≠ w := by
      rintro rfl
      exact is_some_is_none ⟨h9, h7⟩
    rcases Nat.lt_or_gt_of_ne hmw with hlt | hlt
    ·
      obtain ⟨pf', hpf'⟩ :=
        proposal_proof pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy w hho hw x1
      have := h6 m w pf' hlt ⟨h8, hpf'.1⟩
      rw [hX]
      have e1 : (privUnsealAt pcall0 codec (interpretPrivate st) ctx.checks
          w pf').get!.1 =
          (csend (interpretPrivate
            (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy)) m).get! := this
      rw [hpf'.2] at e1
      rw [hY] at e1 ⊢
      simp only [Option.get!_some] at e1
      rw [← e1]
    ·
      have hcw :=
          (csend_next pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          qy w h1 hsg).1 h9
      have hc' :
          (csend (interpretPrivate (simNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy)) w).isSome =
            true := by rw [hcw]; exact h9
      have := h6 w m pf hlt ⟨hc', hpf.1⟩
      have e1 : (privUnsealAt pcall0 codec (interpretPrivate st)
          ctx.checks m pf).get!.1 =
          (csend (interpretPrivate
            (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy)) w).get! := this
      rw [hpf.2, hcw, hX] at e1
      simp only [Option.get!_some] at e1
      rw [hY, hX, e1]

theorem csendsAgree_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : PI st)
    (h5 : StepGood pcall0 cparams crypto codec st tr qy)
    (h6 : match tr.base with
      | .local_ _ ctx _ =>
        ValidContextMergePost (interpretPrivateCall pcall0 codec)
          (interpretPrivate st)
          (interpretPrivate (simNext pcall0 cparams crypto codec st tr qy))
            ctx.checks
      | .global _ => True) :
    CsendsAgree
        (interpretPrivate (simNext pcall0 cparams crypto codec st tr qy)) := by
  have hpi := h4
  obtain ⟨ -, -, hag, -, -, -, -⟩ := h4
  intro w w' ⟨hw, hw'⟩
  have cw := csend_next pcall0 cparams crypto codec st tr qy w h1 h5
  have cw' := csend_next pcall0 cparams crypto codec st tr qy w' h1 h5
  have new :=
      fun m v => csendsAgree_new pcall0 cparams crypto codec st tr qy m v h1
      h2 h3 hpi h5 h6
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    cases hs : (csend (interpretPrivate st) w).isSome <;>
      cases hs' : (csend (interpretPrivate st) w').isSome
    ·
      have hn : (csend (interpretPrivate st) w).isNone =
          true := by simpa using hs
      have hn' : (csend (interpretPrivate st) w').isNone =
          true := by simpa using hs'
      rcases em_imp cw.2 (fun h => h) with r | r
      · rw [r] at hw; exact absurd hs (by rw [hw]; simp)
      · rcases em_imp cw'.2 (fun h => h) with r' | r'
        · rw [r'] at hw'; exact absurd hs' (by rw [hw']; simp)
        · have r : _ := Classical.not_not.1 r
          have r' : _ := Classical.not_not.1 r'
          cases l with
          | message created src msg presigs =>
            simp only at r r'
            cases hdec : codec.dec msg with
            | none => rw [hdec] at r; exact r.elim
            | some mm =>
              rw [hdec] at r r'
              have : w = w' := r.symm.trans r'
              rw [this]
          | timeout _ => exact r.elim
          | interrupt => exact r.elim
    · have hn : (csend (interpretPrivate st) w).isNone =
          true := by simpa using hs
      rw [new w w' hn hw hs', ← cw'.1 hs']
    · have hn' : (csend (interpretPrivate st) w').isNone =
          true := by simpa using hs'
      rw [new w' w hn' hw' hs, ← cw.1 hs]
    · rw [cw.1 hs, cw'.1 hs']
      exact hag w w' ⟨hs, hs'⟩

theorem leaderHonest_is {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (e : Nat) :
    AbstractSlotMultiview.LeaderHonest (aState codec st) e ↔ LeaderOk st e := by
  obtain ⟨-, -, -, a2, a3, a4⟩ := ast_facts codec st
  rw [AbstractSlotMultiview.leaderHonest_iff]
  unfold LeaderOk
  simp only [aState, a2, a3]
  have hp : (interpretExtraAt st).params = interpretParams st := rfl
  rw [hp]
  constructor
  · rintro ⟨hl, hs⟩
    refine ⟨hl, ?_⟩
    rw [a4 _ hl] at hs
    revert hs
    cases st.nodes[AbstractSlotMultiview.leader (interpretParams st)
        st.nodes.length e]!.isSome <;> simp
  · rintro ⟨hl, hs⟩
    refine ⟨hl, ?_⟩
    rw [a4 _ hl, hs]
    rfl

theorem leaderRetired_is {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (e : Nat) (h1 : InvarAt st) : RoundLeaderRetired st e →
      AbstractSlotMultiview.LeaderRetired (aState codec st) e := by
  obtain ⟨-, -, -, a2, a3, a4⟩ := ast_facts codec st
  rintro ⟨hl, hs, hm, hr⟩
  rw [AbstractSlotMultiview.leaderRetired_iff]
  simp only [aState, a2, a3]
  have hp : (interpretExtraAt st).params = interpretParams st := rfl
  rw [hp]
  refine ⟨hl, ?_, ?_⟩
  · rw [a4 _ hl, hs]; rfl
  · rw [a4 _ hl, hs]
    simp only [↓reduceIte, Option.get!_some, interpretNodeAt, decide_eq_true_eq]
    exact ⟨e, hm, hr⟩

theorem leaderRetired_step_d {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (dest : NodeID) (ctx : SlotMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (qy : Option Query) (e : Nat) (h1 : InvarAt st)
    (h2 : StepGood pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy) :
    let st' :=
      simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy
    let lret : Prop := RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e ∧
      dest = AbstractSlotMultiview.leader (interpretParams st) st.nodes.length e
    (¬ lret → (RoundLeaderRetired st' e ↔ RoundLeaderRetired st e)) ∧
    (lret → RoundLeaderRetired st e → RoundLeaderRetired st' e) ∧
    (lret → RoundLeaderOk st e →
      (Dafny.IMap.get st.extra e (h1.1 e)).send.isSome = true →
      RoundLeaderRetired st' e) := by
  intro st' lret
  obtain ⟨hv, hd, hfp, hrr, h6, h7⟩ := h2
  obtain ⟨hP, -⟩ := leaders_step pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ qy h1
  obtain ⟨-, hlen, hsome, -⟩ := step_nodes_shape pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ qy
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy hv
  have hRL : RoundLeaderRetired st' e ↔
      (let L := AbstractSlotMultiview.leader (interpretParams st)
          st.nodes.length e
       L < st.nodes.length ∧ st.nodes[L]!.isSome = true ∧
         ∃ h : Dafny.IMap.Mem st'.nodes[L]!.get! e,
           (Dafny.IMap.get st'.nodes[L]!.get! e h).retired = true) := by
    show
      (let L := AbstractSlotMultiview.leader (interpretParams st')
        st'.nodes.length e
      L < st'.nodes.length ∧ st'.nodes[L]!.isSome = true ∧ _) ↔ _
    dsimp only
    rw [hP, hlen]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, by rw [← hsome _ a]; exact b, c⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, by rw [hsome _ a]; exact b, c⟩
  rw [hRL]
  dsimp only
  generalize hLdef :
      AbstractSlotMultiview.leader (interpretParams st) st.nodes.length e =
      L at *
  by_cases hL : HonestAt st L
  swap
  · have hnr : ¬ RoundLeaderRetired st e := by
      rintro ⟨a, b, -⟩
      exact hL (by rw [← hLdef]; exact ⟨a, b⟩)
    refine ⟨fun _ => ⟨fun ⟨a, b, _⟩ => absurd ⟨a, b⟩ hL, fun h => absurd h hnr⟩,
      fun _ h => absurd h hnr, fun _ ⟨⟨a, b⟩, _⟩ _ =>
        absurd (by rw [← hLdef]; exact ⟨a, b⟩) hL⟩
  have hRL0 : RoundLeaderRetired st e ↔
      ∃ h : Dafny.IMap.Mem st.nodes[L]!.get! e,
        (Dafny.IMap.get st.nodes[L]!.get! e h).retired = true := by
    show
      (let L' := AbstractSlotMultiview.leader (interpretParams st)
        st.nodes.length e
      L' < st.nodes.length ∧ st.nodes[L']!.isSome = true ∧ _) ↔ _
    dsimp only
    rw [hLdef]
    exact ⟨fun ⟨_, _, c⟩ => c, fun c => ⟨hL.1, hL.2, c⟩⟩
  rw [hRL0]
  obtain ⟨h, hn, -, hn', heq⟩ := stepNode_at pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ qy L e h1 trivial hL
  have hpost : (∃ h : Dafny.IMap.Mem st'.nodes[L]!.get! e,
      (Dafny.IMap.get st'.nodes[L]!.get! e h).retired = true) ↔
      (epochNodeNext pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy L
        (Dafny.IMap.get st.nodes[L]!.get! e hn) e h).retired = true := by
    rw [← heq]; exact ⟨fun ⟨_, r⟩ => r, fun r => ⟨hn', r⟩⟩
  have hpre : (∃ h : Dafny.IMap.Mem st.nodes[L]!.get! e,
      (Dafny.IMap.get st.nodes[L]!.get! e h).retired = true) ↔
      (Dafny.IMap.get st.nodes[L]!.get! e hn).retired = true :=
    ⟨fun ⟨_, r⟩ => r, fun r => ⟨hn, r⟩⟩
  rw [hpost, hpre]
  have hLa := hL.1
  have hLb := hL.2
  simp only [hLa, hLb, true_and]
  by_cases hdl : dest = L
  · subst hdl
    have N := epoch_stepNode_honest pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy e h1 hv hd hrr hfp h6 h7
    obtain ⟨h', hn'', r1, r2, -⟩ := N
    have hlr : lret ↔ RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e := by
      simp only [lret, hLdef, and_true]
    refine ⟨fun hnl => ?_, fun hl hr => ?_, fun hl hok hs => ?_⟩
    · exact Bool.eq_iff_iff.1 (r2 (fun hh => hnl (hlr.2 hh))) |>.trans Iff.rfl
    · exact ((r1 (hlr.1 hl)).2.2.2.2.2).2 (Or.inl hr)
    · exact ((r1 (hlr.1 hl)).2.2.2.2.2).2
          (Or.inr (Or.inr (Or.inl ⟨hok, hLdef.symm, hs⟩)))
  · obtain ⟨_, _, ho⟩ := epoch_step_other_node pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy L e h1 hqm hL (fun h => hdl h.symm)
    rw [ho]
    exact ⟨fun _ => Iff.rfl, fun hl => absurd hl.2 (by rw [hLdef]; exact hdl),
      fun hl => absurd hl.2 (by rw [hLdef]; exact hdl)⟩

theorem send_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : InvarAt st) (h2 : StepGood pcall0 cparams crypto codec st tr qy) :
    ∃ (h : Dafny.IMap.Mem st.extra e)
      (h' : Dafny.IMap.Mem (simNext pcall0 cparams crypto codec st tr qy).extra
          e),
      let st' := simNext pcall0 cparams crypto codec st tr qy
      let ast := aState codec st
      let atr := aTr pcall0 cparams crypto codec st tr qy
      let x := Dafny.IMap.get st.extra e h
      let x' := Dafny.IMap.get st'.extra e h'
      let lead : Prop := match tr.base with
        | .local_ dest _ _ => dest =
            AbstractSlotMultiview.leader (interpretParams st) st.nodes.length e
        | .global _ => False
      let lret : Prop := RetiresAt st codec tr qy e ∧ lead
      let hp : Prop := AbstractSlotMultiview.HonestProposeAt ast atr e ∧
          ¬ RetiringStep st tr
      (LeaderOk st' e ↔ LeaderOk st e) ∧
      (¬ lret → (RoundLeaderRetired st' e ↔ RoundLeaderRetired st e)) ∧
      (lret → RoundLeaderRetired st e → RoundLeaderRetired st' e) ∧
      (lret ∧ RoundLeaderOk st e ∧ x.send.isSome = true →
          RoundLeaderRetired st' e) ∧
      (lret ∧ RoundLeaderOk st e ∧ x.send.isNone = true →
          x'.send.isNone = true) ∧
      (¬ (lret ∧ RoundLeaderOk st e) ∧ x.send.isSome = true →
          x'.send = x.send) ∧
      (¬ (lret ∧ RoundLeaderOk st e) ∧ x.send.isNone = true ∧
        x'.send.isSome = true → (hp ∧ RoundLeaderOk st e ∧
          (match tr.base with
           | .local_ _ ctx _ =>
             match ctx.interrupt () with
             | .propose val pay => x'.send = some (val, some pay)
             | .noop => False
           | .global _ => False)) ∨
        ¬ RoundLeaderOk st e) ∧
      (hp ∧ RoundLeaderOk st e ∧ x.send.isNone = true →
        match tr.base with
        | .local_ _ ctx _ =>
          match ctx.interrupt () with
          | .propose val pay => x'.send = some (val, some pay)
          | .noop => True
        | .global _ => True) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h2.2.1 id
  | local_ dest ctx l =>
    have hSG := h2
    obtain ⟨hv, hd, hfp, hrr, h6, h7⟩ := h2
    have hd' : HonestAt st dest := hd
    obtain ⟨q, rfl, habs, hcase⟩ :=
      epochTr_cases_a pcall0 cparams crypto codec st dest ctx l abs qy e hv hd'
    obtain ⟨hmem, -, hnfrz⟩ := step_extra pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q)
    have hf :
        ¬ FrozenTick pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ :=
        fun h => h.1
    have he := h1.1 e
    have he' := (hmem e).2 he
    refine ⟨he, he', ?_⟩
    have hx : Dafny.IMap.get
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q)).extra e he' =
        epochExtraNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          (some q) e he :=
      i_map_get_of_eq _ _ _ he' (hnfrz hf e he)
    dsimp only
    rw [hx]
    obtain ⟨hR1, hR2, hR3⟩ :=
      leaderRetired_step_d pcall0 cparams crypto codec st dest ctx l abs
      (some q) e h1 hSG
    obtain ⟨-, hlok⟩ :=
      leaders_step pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q) h1
    obtain ⟨he2, E⟩ := epoch_step_extra_honest pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q) e h1 hv hd h6 h7
    dsimp only at E
    obtain ⟨-, e3, e4, -, -, -, -⟩ := E
    refine ⟨hlok e, hR1, hR2, fun ⟨hl, hok, hs⟩ => hR3 hl hok hs,
      fun ⟨hl, hok, hs⟩ => ?_,
      fun ⟨hn, hs⟩ => e3 ⟨fun ⟨a, b, c⟩ => hn ⟨⟨a, b⟩, c⟩, hs⟩,
        fun ⟨hn, hs, hs'⟩ => ?_,
      fun ⟨hpp, hok, hs⟩ => ?_⟩
    · rcases e4 ⟨hl.1, hl.2, hok⟩ with h | ⟨hs', -⟩
      · exact h
      · rw [Option.isNone_iff_eq_none] at hs; simp [hs] at hs'
    · by_cases hok : RoundLeaderOk st e
      swap
      · exact Or.inr hok
      left
      rcases hcase with ⟨hb, hnr⟩ | ⟨hb, hr⟩
      · exfalso
        have hx' : epochExtraNext pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ (some q) e
            he = Dafny.IMap.get st.extra e he := by
          simp only [epochExtraNext, hb]
        rw [hx'] at hs'
        rw [Option.isNone_iff_eq_none] at hs; simp [hs] at hs'
      · have hr0 := hr
        obtain ⟨hn0, hT, hreq, hdn, -, hRet⟩ :=
          epoch_reached_a pcall0 cparams crypto codec st
          dest ctx l abs q e h1 hv hd' h6 h7 hb habs hr
        have hx' : epochExtraNext pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ (some q) e
            he = AbstractEphemeralBroadcast.nextBase
              (pcall0 (JoinProgram.codecAt codec e)) crypto
              (JoinProgram.codecAt codec e) (epochSt st e (h1.1 e))
              ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e)
                  l, abs e⟩ := by
          simp only [epochExtraNext, hT]
        have R := round_extra_step pcall0 crypto (JoinProgram.codecAt codec e)
          (epochSt st e (h1.1 e))
          ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
              abs e⟩ hreq
        have hnode : (epochSt st e (h1.1 e)).nodes[dest]!.get! =
            Dafny.IMap.get st.nodes[dest]!.get! e hn0 := by rw [hdn]; rfl
        simp only [hnode] at R
        obtain ⟨hL, hLok, -⟩ := epoch_roundFacts_a st e h1
          (SlotMultiviewImplementation.contextMap q ctx e).unseal_
          (pcall0 (JoinProgram.codecAt codec e)) crypto
            (Dafny.IMap.get st.nodes[dest]!.get! e hn0)
        rw [hx'] at hs' ⊢
        obtain ⟨-, -, -, -, -, r9, -, -⟩ := R
        have hnl :
            ¬ (AbstractEphemeralBroadcast.Retiring (epochSt st e (h1.1 e)).time
            (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
              abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce) ∧
            (AbstractEphemeralBroadcast.proxy
              (SlotMultiviewImplementation.contextMap q ctx e).unseal_
              (pcall0 (JoinProgram.codecAt codec e)) crypto
                (epochSt st e (h1.1 e))
              (Dafny.IMap.get st.nodes[dest]!.get! e hn0)).leaderok = true ∧
            dest = AbstractEphemeralBroadcast.leader
              (epochSt st e (h1.1 e)).extra.params
              (epochSt st e (h1.1 e)).nodes.length) := by
          rintro ⟨a, -, c⟩
          exact hn ⟨⟨hRet.1 a, c.trans hL⟩, hok⟩
        rcases r9 ⟨hnl, hs, hs'⟩ with ⟨hh, hi⟩ | ⟨hm, -⟩
        · obtain ⟨hli, hdl, hlo, -, hci⟩ := hh
          obtain ⟨-, -, -, a2, a3, -⟩ := ast_facts codec st
          have hA : AbstractSlotMultiview.leader (aState codec st).extra.params
              (aState codec st).nodes.length e =
              AbstractSlotMultiview.leader (interpretParams st)
                st.nodes.length e := by
            simp only [aState]; rw [a2, a3]; rfl
          cases l with
          | interrupt =>
            rcases hr with h | h | ⟨-, -, hpr, hep⟩
            · exact absurd h id
            · exact absurd h id
            · refine ⟨⟨⟨⟨hpr, hep.symm⟩, ?_,
                (leaderHonest_is codec st e).2 hok.1⟩,
                fun hrs => hnl ⟨hRet.2 ⟨hr0, hrs⟩, hlo, hdl⟩⟩, hok, ?_⟩
              · show dest =
                  AbstractSlotMultiview.leader (aState codec st).extra.params
                  (aState codec st).nodes.length e
                rw [hA]; exact hdl.trans hL
              · simp only [SlotMultiviewImplementation.contextMap,
                  SlotMultiviewImplementation.interruptImpl, eq_true hep,
                    ↓reduceIte] at hi hci
                simp only [SlotMultiviewImplementation.contextMap]
                show match ctx.interrupt () with
                  | .propose val pay => _ = some (val, some pay)
                  | .noop => False
                revert hci hi
                cases ctx.interrupt () <;> simp
          | _ => exact absurd hli id
        · exact absurd (hLok.2 hok) hm.2.1
    · obtain ⟨⟨hPA, hdst, -⟩, hrs⟩ := hpp
      cases l with
      | interrupt =>
        have hr' : ReachesAt codec
            (⟨.local_ dest ctx .interrupt, abs⟩ : Transition P Nonce)
            (some q) e := by
          simp only [ReachesAt]
          exact Or.inr (Or.inr ⟨rfl, trivial, hPA.1, hPA.2.symm⟩)
        rcases hcase with ⟨hb, hnr⟩ | ⟨hb, hr⟩
        · exact absurd hr' hnr
        · have hr0 := hr
          obtain ⟨hn0, hT, hreq, hdn, -, hRet⟩ :=
            epoch_reached_a pcall0 cparams crypto codec st
            dest ctx .interrupt abs q e h1 hv hd' h6 h7 hb habs hr
          have hx' : epochExtraNext pcall0 cparams crypto codec st
              ⟨.local_ dest ctx .interrupt, abs⟩ (some q) e
              he = AbstractEphemeralBroadcast.nextBase
                (pcall0 (JoinProgram.codecAt codec e)) crypto
                (JoinProgram.codecAt codec e) (epochSt st e (h1.1 e))
                ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e)
                    .interrupt, abs e⟩ := by
            simp only [epochExtraNext, hT]
          have R := round_extra_step pcall0 crypto (JoinProgram.codecAt codec e)
            (epochSt st e (h1.1 e))
            ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e)
                .interrupt, abs e⟩ hreq
          have hnode : (epochSt st e (h1.1 e)).nodes[dest]!.get! =
              Dafny.IMap.get st.nodes[dest]!.get! e hn0 := by rw [hdn]; rfl
          simp only [hnode] at R
          obtain ⟨hL, hLok, -⟩ := epoch_roundFacts_a st e h1
            (SlotMultiviewImplementation.contextMap q ctx e).unseal_
            (pcall0 (JoinProgram.codecAt codec e)) crypto
              (Dafny.IMap.get st.nodes[dest]!.get! e hn0)
          rw [hx']
          obtain ⟨-, -, -, -, -, -, r10, -⟩ := R
          obtain ⟨-, -, -, a2, a3, -⟩ := ast_facts codec st
          have hA : AbstractSlotMultiview.leader (aState codec st).extra.params
              (aState codec st).nodes.length e =
              AbstractSlotMultiview.leader (interpretParams st)
                st.nodes.length e := by
            simp only [aState]; rw [a2, a3]; rfl
          have hdst' : dest = AbstractSlotMultiview.leader (interpretParams st)
              st.nodes.length e := by rw [← hA]; exact hdst
          have hep : e = ctx.epoch := hPA.2.symm
          have hres := r10 ⟨fun ⟨a, _, _⟩ => hrs (hRet.1 a).2,
            ⟨trivial, hdst'.trans hL.symm, hLok.2 hok, hs, by
              simp only [SlotMultiviewImplementation.contextMap,
                SlotMultiviewImplementation.interruptImpl,
                  eq_true hep, ↓reduceIte]
              have := hPA.1
              revert this
              cases ctx.interrupt () <;> simp⟩⟩
          simp only [SlotMultiviewImplementation.contextMap,
            SlotMultiviewImplementation.interruptImpl, eq_true hep,
              ↓reduceIte] at hres
          simp only [SlotMultiviewImplementation.contextMap]
          show match ctx.interrupt () with
            | .propose val pay => _ = some (val, some pay)
            | .noop => True
          revert hres
          cases ctx.interrupt () <;> simp
      | _ => exact absurd hPA id

theorem round_stability_step {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (h1 : match trk.base with
      | .local_ dest _ _ => dest < stk.nodes.length ∧
          stk.nodes[dest]!.isSome = true
      | .global _ => False) :
    match trk.base with
    | .local_ dest ctx _ =>
      let x' := AbstractEphemeralBroadcast.nextBase (pcall0 codec)
          crypto codec stk trk
      let pcall := pcall0 codec
      let u := ctx.unseal_
      let sp := AbstractEphemeralBroadcast.proxy u pcall crypto stk
          stk.nodes[dest]!.get!
      let send := if stk.extra.send.isSome = true ∧
          stk.extra.send.get!.2.isSome = true then
        some stk.extra.send.get!.1 else none
      let dsend := if sp.leaderok = true then send else none
      let newsend : Prop :=
          AbstractEphemeralBroadcast.HonestSendTransitionOk sp trk
      let nodes' :=
          AbstractEphemeralBroadcast.nextNodes pcall crypto codec stk trk
      (stk.extra.pstable = true ∧ ¬ ctx.checkTimedOut () = true ∧
          ¬ AbstractEphemeralBroadcast.Retiring stk.time trk ∧
          (stk.stable = true ∨
              ¬ AbstractEphemeralBroadcast.PerturbProtocolStable sp trk) →
        x'.pstable = true) ∧
      (¬ AbstractEphemeralBroadcast.Retiring stk.time trk →
        x'.deadline = AbstractEphemeralBroadcast.nextDeadline stk.extra.deadline
            trk.abs.deadline stk.stable stk.time stk.delay
              (decide (AbstractEphemeralBroadcast.AllDelivered nodes'))
            stk.extra.pstable x'.pstable dsend (decide newsend))
    | .global _ => True := by
  obtain ⟨b, a⟩ := trk
  cases b with
  | global g => exact h1.elim
  | local_ dest ctx l =>
    have hc : dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome = true := h1
    simp only [AbstractEphemeralBroadcast.nextBase_old, hc, not_true_eq_false,
        and_self, ↓reduceIte]
    simp only [AbstractEphemeralBroadcast.nextExtra]
    refine ⟨fun ⟨hp, ht, hnr, hs⟩ => ?_, fun hnr => ?_⟩
    · simp only [AbstractEphemeralBroadcast.NextProtocolStable,
          decide_eq_true_eq]
      split_ifs with hcond
      · simp only [AbstractEphemeralBroadcast.proxy_old] at hs ⊢
        rcases hs with hs | hs
        · exact Or.inl hs
        · exact Or.inr (Or.inl hs)
      · exact absurd ⟨hp, ht, hnr⟩ hcond
    · have hnr' : ¬ AbstractEphemeralBroadcast.Retiring
          (AbstractEphemeralBroadcast.proxy ctx.unseal_
          (pcall0 codec) crypto stk stk.nodes[dest]!.get!).time
          { base := EnumeratedNetwork.Transition.local_ dest ctx l, abs := a } := hnr
      simp only [hnr', ↓reduceIte]
      by_cases hh : AbstractEphemeralBroadcast.HonestSendTransitionOk
          (AbstractEphemeralBroadcast.proxy ctx.unseal_ (pcall0 codec) crypto
              stk stk.nodes[dest]!.get!)
          { base := EnumeratedNetwork.Transition.local_ dest ctx l, abs := a }
      · have hi := hh.2.2.2.2
        simp only [hh, ↓reduceIte, decide_true]
        revert hi
        cases ctx.interrupt () with
        | send val proof ocert => intro _; rfl
        | wake _ => intro hi; exact hi.elim
        | noop => intro hi; exact hi.elim
      · simp only [hh, ↓reduceIte, decide_false, Option.isSome_none]
        rfl

theorem list_ext_bang {α : Type} [Inhabited α] (l1 l2 : List α)
    (h : l1.length = l2.length)
    (h' : ∀ i, i < l1.length → l1[i]! = l2[i]!) : l1 = l2 := by
  apply List.ext_getElem h
  intro i hi1 hi2
  have := h' i hi1
  rwa [getElem!_pos l1 i hi1, getElem!_pos l2 i hi2] at this

theorem opt_some_get_bang {α : Type} [Inhabited α] {o : Option α}
    (h : o.isSome = true) : o = some o.get! := by
  cases o <;> simp_all

theorem get_bang_set {α : Type} [Inhabited α] (l : List α) (d i : Nat) (v : α)
    (hi : i < l.length) : (l.set d v)[i]! = if i = d then v else l[i]! := by
  rw [getElem!_pos _ i (by simpa using hi), getElem!_pos l i hi,
      List.getElem_set]
  by_cases h : i = d
  · subst h; simp
  · simp [h, Ne.symm h]

theorem epoch_nodes_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr)
    (h4 : match (epochTr pcall0 cparams crypto codec st tr qy e).base with
      | .local_ _ _ _ => True
      | .global _ => False) :
    ∃ h : Dafny.IMap.Mem st.extra e,
      let st' := simNext pcall0 cparams crypto codec st tr qy
      let codeck := JoinProgram.codecAt codec e
      nodesAt (interpretPrivate st') e =
        AbstractEphemeralBroadcast.nextNodes (pcall0 codeck) crypto codeck
          (epochSt st e h)
          (epochTr pcall0 cparams crypto codec st tr qy e) := by
  have hc := epochTr_cases pcall0 cparams crypto codec st tr qy e h2 h3
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    obtain ⟨q, rfl, hc⟩ := hc
    have hb : (epochTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q) e).base =
        .local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l := by
      rcases hc with ⟨hb, -⟩ | ⟨hb, -⟩
      · rw [hb] at h4; exact h4.elim
      · exact hb
    obtain ⟨he, he', l1, l2, l3, l4⟩ :=
      epoch_nodes_step pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q) e h1 h2 trivial
    refine ⟨he, ?_⟩
    have hd : HonestAt st dest := h3
    have hds : (epochSt st e he).nodes[dest]!.isSome = true := by
      rw [(l3 dest hd.1).2]; exact hd.2
    have hR : AbstractEphemeralBroadcast.nextNodes
        (pcall0 (JoinProgram.codecAt codec e)) crypto
        (JoinProgram.codecAt codec e) (epochSt st e he)
        (epochTr pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ (some q) e) =
        (epochSt st e he).nodes.set dest
          (some (AbstractEphemeralBroadcast.nextNodeLocal
          (pcall0 (JoinProgram.codecAt codec e)) crypto
            (JoinProgram.codecAt codec e)
          (AbstractEphemeralBroadcast.proxy
            (SlotMultiviewImplementation.contextMap q ctx e).unseal_
            (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e he)
            (epochSt st e he).nodes[dest]!.get!)
          (epochTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
              (some q) e))) := by
      simp only [AbstractEphemeralBroadcast.nextNodes_old, hb]
      split
      · rfl
      · rename_i hn; exact absurd ⟨l2 ▸ hd.1, hds⟩ hn
    dsimp only
    rw [hR]
    change (epochSt (simNext pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q)) e he').nodes = _
    apply list_ext_bang
    · simp [l1]
    · intro i hi
      have hi0 : i < st.nodes.length := by rw [← l2, ← l1]; exact hi
      rw [get_bang_set _ _ _ _ (l2 ▸ hi0)]
      cases hs : st.nodes[i]!.isSome
      · have hid : i ≠ dest := fun h => by subst h; rw [hd.2] at hs; cases hs
        simp only [hid, ↓reduceIte]
        have := (l3 i hi0)
        rw [hs] at this
        have n1 : (epochSt
            (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            (some q)) e he').nodes[i]! = none :=
          Option.not_isSome_iff_eq_none.1 (by rw [this.1, this.2]; simp)
        have n2 : (epochSt st e he).nodes[i]! = none :=
          Option.not_isSome_iff_eq_none.1 (by rw [this.2]; simp)
        rw [n1, n2]
      · obtain ⟨hn, a, b⟩ := l4 i hi0 hs
        have hs' : (epochSt (simNext pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ (some q))
            e he').nodes[i]!.isSome =
              true := by rw [(l3 i hi0).1, (l3 i hi0).2, hs]
        rw [opt_some_get_bang hs', b]
        by_cases hid : i = dest
        · subst hid
          simp only [↓reduceIte, a]
          simp only [epochNodeNext, AbstractEphemeralBroadcast.nextNode,
              hb, ↓reduceIte]
        · simp only [hid, ↓reduceIte]
          obtain ⟨_, _, ho⟩ :=
            epoch_step_other_node pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ (some q) i e h1 h2 ⟨hi0, hs⟩ hid
          rw [ho]
          have hs0 : (epochSt st e he).nodes[i]!.isSome =
              true := by rw [(l3 i hi0).2, hs]
          rw [opt_some_get_bang hs0, a]

theorem nextDeadline_cases (dl dl' : Option Time) (stable : Bool)
    (time delay : Time) (delivered' pstable pstable' : Bool)
    (dsend : Option ViewValue) (newsend : Bool) :
    let r := AbstractEphemeralBroadcast.nextDeadline dl dl' stable time delay
      delivered' pstable pstable' dsend newsend
    (r.isSome = true → dsend.isSome = true ∨ newsend = true) ∧
    (delivered' = false ∧ dsend.isSome = true ∧ dl.isSome = true ∧
      pstable' = true → r.isSome = true ∧
        (r.get! = dl.get! ∨ (time ≤ r.get! ∧ r.get! ≤ dl.get!))) ∧
    (delivered' = false ∧ dsend = none ∧ stable = true ∧ pstable' = true ∧
      newsend = true →
      r.isSome = true ∧ AbstractSlotMultiview.ValidAcquire r.get! time delay) ∧
    (delivered' = false ∧ dsend = none ∧ newsend = false → r = none) := by
  intro r
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_contra hc
    simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hc
    obtain ⟨h1, h2⟩ := hc
    simp [r, AbstractEphemeralBroadcast.nextDeadline, h1, h2] at h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [r, AbstractEphemeralBroadcast.nextDeadline, h1, h2, h3, h4,
      Bool.false_eq_true,
      ↓reduceIte, and_self, Option.isSome_some, Option.get!_some, true_and]
    split_ifs with h5
    · exact Or.inr ⟨h5.2.1, h5.2.2⟩
    · exact Or.inl rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [r, AbstractEphemeralBroadcast.nextDeadline, h1, h2, h3, h4, h5,
      Bool.false_eq_true,
      ↓reduceIte, Option.isSome_none, false_and, and_self, Option.isSome_some,
        Option.get!_some,
      true_and]
    split_ifs with h6
    · obtain ⟨-, a, b⟩ := h6
      exact ⟨a, b⟩
    · unfold AbstractSlotMultiview.ValidAcquire
      unfold Time at *
      omega
  · obtain ⟨h1, h2, h3⟩ := h
    simp [r, AbstractEphemeralBroadcast.nextDeadline, h1, h2, h3]

theorem mem_sentOf_iff {P : Type} (s : State P) (e : Nat)
    (h : Dafny.IMap.Mem s.extra e) : Dafny.IMap.Mem (sentOf s) e ↔
      RoundLeaderOk s e ∧ (Dafny.IMap.get s.extra e h).send.isSome = true := by
  unfold Dafny.IMap.Mem sentOf
  simp only [h, dite_true]
  split_ifs with hh
  · simp [hh]
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact hh

theorem proposeAt_local {P Nonce : Type} (dest : NodeID)
    (ctx : SlotMultiviewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractSlotMultiview.ExtraTransition P) (e : Nat) :
    AbstractSlotMultiview.ProposeAt
      (⟨.local_ dest ctx l, a⟩ : AbstractSlotMultiview.Transition P Nonce) e ↔
      l = .interrupt ∧ (∃ val pay, ctx.interrupt () = .propose val pay) ∧
        ctx.epoch = e := by
  unfold AbstractSlotMultiview.ProposeAt
  cases l with
  | interrupt =>
    simp only [true_and]
    cases ctx.interrupt () <;> simp
  | _ => simp

theorem epoch_stability_honest {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : PI st)
    (h5 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    ∃ (h : Dafny.IMap.Mem st.extra e)
      (h' : Dafny.IMap.Mem (simNext pcall0 cparams crypto codec st tr qy).extra
          e),
      let st' := simNext pcall0 cparams crypto codec st tr qy
      let ast := aState codec st
      let atr := aTr pcall0 cparams crypto codec st tr qy
      let x := Dafny.IMap.get st.extra e h
      let x' := Dafny.IMap.get st'.extra e h'
      let D : Prop := AbstractEphemeralBroadcast.AllDelivered
        (nodesAt (interpretPrivate st') e)
      let ret := RetiringStep st tr
      Dafny.IMap.Mem st'.extra e ∧
      (x.pstable = true ∧ AbstractSlotMultiview.KeepsStable ast atr e →
          x'.pstable = true) ∧
      (x'.pstable = true ∧ ¬ ret ∧ Dafny.IMap.Mem (sentOf st) e ∧
          x.deadline.isSome = true ∧ ¬ D → x'.deadline.isSome = true ∧
        (x'.deadline.get! = x.deadline.get! ∨
          (st.time ≤ x'.deadline.get! ∧ x'.deadline.get! ≤ x.deadline.get!))) ∧
      (x'.pstable = true ∧ ¬ ret ∧
          AbstractSlotMultiview.HonestProposeAt ast atr e ∧
          ¬ Dafny.IMap.Mem (sentOf st) e ∧ st.stable = true ∧ ¬ D →
        x'.deadline.isSome = true ∧
        AbstractSlotMultiview.ValidAcquire x'.deadline.get! st.time st.delay) ∧
      (x'.pstable = true ∧ ¬ ret ∧ ¬ Dafny.IMap.Mem (sentOf st) e ∧
          ¬ AbstractSlotMultiview.HonestProposeAt ast atr e ∧ ¬ D →
        x'.deadline.isNone = true ∨
          (x.deadline.isSome = true ∧ x'.deadline = x.deadline)) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    have hSG := good_step_is_early pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy h1 h2 h3 h4 h5
    obtain ⟨hv, -, -, -, h6, h7⟩ := hSG
    have hd : HonestAt st dest := h3
    obtain ⟨q, rfl, habs, hcase⟩ :=
      epochTr_cases_a pcall0 cparams crypto codec st dest ctx l abs qy e hv hd
    obtain ⟨ -, -, -, -, -, hsp, -⟩ := h4
    obtain ⟨-, hlo⟩ := leaders_step pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ (some q) h1
    have hlh := leaderHonest_is codec st e
    have he := h1.1 e
    obtain ⟨a0, -, -, a2, a3, -⟩ := ast_facts codec st
    obtain ⟨he', hx'⟩ :=
      step_extra_local pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q) e trivial he
    refine ⟨he, he', ?_⟩
    dsimp only
    have hS := mem_sentOf_iff st e he
    rw [hS, hx']
    have hsent : ∀ (hL : RoundLeaderOk st e)
        (hs : (Dafny.IMap.get st.extra e he).send.isSome = true),
        ((aState codec st).extra.sent e).isSome = true := by
      intro hL hs
      have : Dafny.IMap.Mem (sentOf st) e := hS.2 ⟨hL, hs⟩
      simp only [aState]; rw [a2]; exact this
    have hA : AbstractSlotMultiview.leader (aState codec st).extra.params
        (aState codec st).nodes.length e =
        AbstractSlotMultiview.leader (interpretParams st)
          st.nodes.length e := by
      simp only [aState]; rw [a2, a3]; rfl
    rcases hcase with ⟨hb, hnr⟩ | ⟨hb, hr⟩
    · have hxe : epochExtraNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ (some q) e
          he = Dafny.IMap.get st.extra e he := by
        simp only [epochExtraNext, hb]
      rw [hxe]
      refine ⟨he', fun h => h.1, fun h => ⟨h.2.2.2.1, Or.inl rfl⟩,
          fun h => ?_, fun _ => ?_⟩
      · exfalso
        obtain ⟨hl, ⟨val, pay, hi⟩, hep⟩ :=
            (proposeAt_local dest ctx l _ e).1 h.2.2.1.1
        subst hl
        apply hnr
        simp only [ReachesAt]
        exact Or.inr (Or.inr ⟨rfl, trivial, by rw [hi]; trivial, hep.symm⟩)
      · cases hdl : (Dafny.IMap.get st.extra e he).deadline
        · left; rfl
        · right; exact ⟨rfl, rfl⟩
    · obtain ⟨hn0, hT, hreq, hdn, -, hRet⟩ :=
        epoch_reached_a pcall0 cparams crypto codec st
        dest ctx l abs q e h1 hv hd h6 h7 hb habs hr
      have hxe : epochExtraNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ (some q) e he =
            (AbstractEphemeralBroadcast.nextBase
              (pcall0 (JoinProgram.codecAt codec e)) crypto
              (JoinProgram.codecAt codec e) (epochSt st e he)
              (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
              abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce)) := by
        simp only [epochExtraNext, hT]
      rw [hxe]
      have hnode : (epochSt st e he).nodes[dest]!.get! =
          Dafny.IMap.get st.nodes[dest]!.get! e hn0 := by rw [hdn]; rfl
      have hrs :=
          round_stability_step pcall0 crypto (JoinProgram.codecAt codec e)
          (epochSt st e he)
          (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
          abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce) hreq
      obtain ⟨R1, R2⟩ := hrs
      obtain ⟨_, hnn⟩ := epoch_nodes_next pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ (some q) e h1
          (query_matches_of_validity pcall0 cparams crypto codec st _ _ hv) hd
        (by rw [hT]; trivial)
      rw [hT] at hnn
      obtain ⟨hL, hlok, -⟩ := epoch_roundFacts_a st e h1
        (SlotMultiviewImplementation.contextMap q ctx e).unseal_
        (pcall0 (JoinProgram.codecAt codec e)) crypto
        (epochSt st e he).nodes[dest]!.get!
      have hnR : ¬ RetiringStep st ⟨.local_ dest ctx l, abs⟩ →
          ¬ AbstractEphemeralBroadcast.Retiring (epochSt st e he).time
            (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
              abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce) :=
        fun hn hrt => hn (hRet.1 hrt).2
      have hHS : AbstractEphemeralBroadcast.HonestSendTransitionOk
          (AbstractEphemeralBroadcast.proxy
          (SlotMultiviewImplementation.contextMap q ctx e).unseal_
          (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e he)
          (epochSt st e he).nodes[dest]!.get!)
          (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
          abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce) →
          AbstractSlotMultiview.HonestProposeAt (aState codec st)
            (aTr pcall0 cparams crypto codec st
                ⟨.local_ dest ctx l, abs⟩ (some q)) e ∧
          (Dafny.IMap.get st.extra e he).send.isNone = true := by
        intro hh
        obtain ⟨hl, hdl, hlk, hsn, hi⟩ := hh
        refine ⟨⟨?_, ?_, (hlh.2 (hlok.1 hlk).1)⟩, hsn⟩
        · cases l with
          | interrupt =>
            simp only [SlotMultiviewImplementation.contextMap,
              SlotMultiviewImplementation.interruptImpl] at hi
            split_ifs at hi with hep
            · revert hi
              cases hpr : ctx.interrupt () with
              | propose val pay =>
                intro _
                exact (proposeAt_local dest ctx _ _ e).2
                    ⟨rfl, ⟨val, pay, hpr⟩, hep.symm⟩
              | noop => intro hi; exact hi.elim
            · exact hi.elim
          | _ => exact hl.elim
        · show dest =
            AbstractSlotMultiview.leader (aState codec st).extra.params
            (aState codec st).nodes.length e
          rw [hA, ← hL]
          exact hdl
      have hHS' : AbstractSlotMultiview.HonestProposeAt (aState codec st)
            (aTr pcall0 cparams crypto codec st
                ⟨.local_ dest ctx l, abs⟩ (some q)) e →
          RoundLeaderOk st e →
          (Dafny.IMap.get st.extra e he).send.isNone = true →
          AbstractEphemeralBroadcast.HonestSendTransitionOk
            (AbstractEphemeralBroadcast.proxy
              (SlotMultiviewImplementation.contextMap q ctx e).unseal_
              (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e he)
              (epochSt st e he).nodes[dest]!.get!)
            (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
              abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce) := by
        rintro ⟨hpa, hdl, -⟩ hok hsn
        obtain ⟨hl, ⟨val, pay, hpr⟩, hep⟩ :=
            (proposeAt_local dest ctx l _ e).1 hpa
        subst hl
        refine ⟨trivial, ?_, hlok.2 hok, hsn, ?_⟩
        · have hdl' : dest = AbstractSlotMultiview.leader (interpretParams st)
              st.nodes.length e := by rw [← hA]; exact hdl
          rw [hdl', ← hL]
          rfl
        · simp only [SlotMultiviewImplementation.contextMap,
                     SlotMultiviewImplementation.interruptImpl,
            hep, ↓reduceIte, hpr]
      have hdel : ¬ AbstractEphemeralBroadcast.AllDelivered
          (nodesAt (interpretPrivate
            (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            (some q))) e) →
          decide
            (AbstractEphemeralBroadcast.AllDelivered
              (AbstractEphemeralBroadcast.nextNodes
              (pcall0 (JoinProgram.codecAt codec e)) crypto
              (JoinProgram.codecAt codec e) (epochSt st e he)
              (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
              abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce))) =
            false := by
        intro hD
        rw [← hnn]
        simp [hD]
      have hND :=
        nextDeadline_cases (epochSt st e he).extra.deadline (abs e).deadline
        (epochSt st e he).stable (epochSt st e he).time (epochSt st e he).delay
        (decide (AbstractEphemeralBroadcast.AllDelivered
            (AbstractEphemeralBroadcast.nextNodes
            (pcall0 (JoinProgram.codecAt codec e)) crypto
            (JoinProgram.codecAt codec e) (epochSt st e he)
            (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
            abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce))))
        (epochSt st e he).extra.pstable (AbstractEphemeralBroadcast.nextBase
            (pcall0 (JoinProgram.codecAt codec e)) crypto
            (JoinProgram.codecAt codec e) (epochSt st e he)
            (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
            abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce)).pstable
        (if (AbstractEphemeralBroadcast.proxy
          (SlotMultiviewImplementation.contextMap q ctx e).unseal_
          (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e he)
          (epochSt st e he).nodes[dest]!.get!).leaderok = true
          then (if (epochSt st e he).extra.send.isSome = true ∧
                 (epochSt st e he).extra.send.get!.2.isSome = true then
            some (epochSt st e he).extra.send.get!.1 else none) else none)
        (decide (AbstractEphemeralBroadcast.HonestSendTransitionOk
            (AbstractEphemeralBroadcast.proxy
            (SlotMultiviewImplementation.contextMap q ctx e).unseal_
            (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e he)
            (epochSt st e he).nodes[dest]!.get!)
            (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
            abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce)))
      simp only at hND
      refine
        ⟨he', fun ⟨hp, hk⟩ => ?_, fun ⟨hp', hnret, ⟨hL', hs⟩, hdl, hD⟩ => ?_,
        fun ⟨hp', hnret, hpa, hns, hstab, hD⟩ =>
          ?_, fun ⟨hp', hnret, hns, hnpa, hD⟩ => ?_⟩
      · obtain ⟨hst, hnret', hstab⟩ := hk
        apply R1 ⟨hp, hst, fun hrt => hnret' hrt.1, ?_⟩
        rcases hstab with hs | hs
        · left; exact hs
        · right
          intro hpert
          apply hs
          simp only [AbstractSlotMultiview.PerturbAt, aTr]
          rcases hpert with h | h | h | h
          · by_cases hLo : LeaderOk st e
            · right; right; right; right
              have hrr : RoundLeaderRetired st e := by
                by_contra hc; exact h (hlok.2 ⟨hLo, hc⟩)
              exact leaderRetired_is codec st e h1 hrr
            · left; rwa [hlh]
          · right; right; right; left; exact h
          · by_cases hok : RoundLeaderOk st e
            · right; right; left
              exact ⟨h.1, hsent hok h.2⟩
            · by_cases hLo : LeaderOk st e
              · right; right; right; right
                have hrr : RoundLeaderRetired st e := by
                  by_contra hc; exact hok ⟨hLo, hc⟩
                exact leaderRetired_is codec st e h1 hrr
              · left; rwa [hlh]
          · right; left
            obtain ⟨hl, hi⟩ := h
            cases l with
            | interrupt =>
              simp only [SlotMultiviewImplementation.contextMap,
                SlotMultiviewImplementation.interruptImpl] at hi
              split_ifs at hi with hep
              · revert hi
                cases hpr : ctx.interrupt () with
                | propose val pay =>
                  intro _
                  exact (proposeAt_local dest ctx _ _ e).2
                      ⟨rfl, ⟨val, pay, hpr⟩, hep.symm⟩
                | noop => intro hi; exact hi.elim
              · exact hi.elim
            | _ => exact hl.elim
      · have hs2 := hsp e he ⟨hL', hs⟩
        have hs' : (epochSt st e he).extra.send.isSome = true := hs
        have hs2' : (epochSt st e he).extra.send.get!.2.isSome = true := hs2
        have hds : (if (AbstractEphemeralBroadcast.proxy
          (SlotMultiviewImplementation.contextMap q ctx e).unseal_
          (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e he)
          (epochSt st e he).nodes[dest]!.get!).leaderok = true
          then (if (epochSt st e he).extra.send.isSome = true ∧
                 (epochSt st e he).extra.send.get!.2.isSome = true then
            some (epochSt st e he).extra.send.get!.1 else none) else
                 none).isSome = true := by
          simp only [hlok.2 hL', ↓reduceIte, hs', hs2', and_self,
              Option.isSome_some]
        rw [R2 (hnR hnret)]
        exact hND.2.1 ⟨hdel hD, hds, hdl, hp'⟩
      · have hLo : LeaderOk st e := hlh.1 hpa.2.2
        have hnrr : ¬ RoundLeaderRetired st e := by
          intro hrr
          have hdl := hpa.2.1
          have hdl' : dest = AbstractSlotMultiview.leader (interpretParams st)
              st.nodes.length e := by rw [← hA]; exact hdl
          have hro : RetiredOf st.nodes[dest]!.get! := by
            rw [hdl']; exact ⟨e, hrr.2.2⟩
          have hret := h7 ⟨hd, hro⟩
          apply hnret
          obtain ⟨hl, -, -⟩ := (proposeAt_local dest ctx l _ e).1 hpa.1
          subst hl
          exact ⟨hret, trivial⟩
        have hok : RoundLeaderOk st e := ⟨hLo, hnrr⟩
        have hsn : (epochSt st e he).extra.send.isSome = false := by
          cases hh : (epochSt st e he).extra.send.isSome
          · rfl
          · exact absurd ⟨hok, hh⟩ hns
        have hds : (if (AbstractEphemeralBroadcast.proxy
          (SlotMultiviewImplementation.contextMap q ctx e).unseal_
          (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e he)
          (epochSt st e he).nodes[dest]!.get!).leaderok = true
          then (if (epochSt st e he).extra.send.isSome = true ∧
                 (epochSt st e he).extra.send.get!.2.isSome = true then
            some (epochSt st e he).extra.send.get!.1 else none) else none) =
                 none := by
          simp only [hlok.2 hok, ↓reduceIte, hsn, Bool.false_eq_true, false_and]
        have hnew := hHS' hpa hok
            (by show (epochSt st e he).extra.send.isNone =
                 true; simpa using hsn)
        rw [R2 (hnR hnret)]
        exact hND.2.2.1 ⟨hdel hD, hds, hstab, hp', by simpa using hnew⟩
      · have hds : (if (AbstractEphemeralBroadcast.proxy
          (SlotMultiviewImplementation.contextMap q ctx e).unseal_
          (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e he)
          (epochSt st e he).nodes[dest]!.get!).leaderok = true
          then (if (epochSt st e he).extra.send.isSome = true ∧
                 (epochSt st e he).extra.send.get!.2.isSome = true then
            some (epochSt st e he).extra.send.get!.1 else none) else none) =
                 none := by
          by_cases hok : RoundLeaderOk st e
          · have hsn : (epochSt st e he).extra.send.isSome = false := by
              cases hh : (epochSt st e he).extra.send.isSome
              · rfl
              · exact absurd ⟨hok, hh⟩ hns
            simp only [hlok.2 hok, ↓reduceIte, hsn,
                Bool.false_eq_true, false_and]
          · have : (AbstractEphemeralBroadcast.proxy
                (SlotMultiviewImplementation.contextMap q ctx e).unseal_
                (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e he)
                (epochSt st e he).nodes[dest]!.get!).leaderok = false := by
              cases hh : (AbstractEphemeralBroadcast.proxy
                  (SlotMultiviewImplementation.contextMap q ctx e).unseal_
                  (pcall0 (JoinProgram.codecAt codec e)) crypto
                  (epochSt st e he)
                  (epochSt st e he).nodes[dest]!.get!).leaderok
              · rfl
              · exact absurd (hlok.1 hh) hok
            simp only [this, Bool.false_eq_true, ↓reduceIte]
        have hnew : decide (AbstractEphemeralBroadcast.HonestSendTransitionOk
            (AbstractEphemeralBroadcast.proxy
            (SlotMultiviewImplementation.contextMap q ctx e).unseal_
            (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e he)
            (epochSt st e he).nodes[dest]!.get!)
            (⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
            abs e⟩ : AbstractEphemeralBroadcast.Transition P Nonce)) =
            false := by
          simp only [decide_eq_false_iff_not]
          exact fun hh => hnpa (hHS hh).1
        left
        rw [R2 (hnR hnret), hND.2.2.2 ⟨hdel hD, hds, hnew⟩]
        rfl

theorem epoch_step_vproof_early {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
 :
    match tr.base with
    | .local_ dest ctx l =>
      ∃ (he : Dafny.IMap.Mem st.extra e)
        (hn : Dafny.IMap.Mem st.nodes[dest]!.get! e),
        let n := Dafny.IMap.get st.nodes[dest]!.get! e hn
        let n' := epochNodeNext pcall0 cparams crypto codec st tr qy dest n e he
        let priv := interpretPrivate st
        let checks := ctx.checks
        let msgE : Prop :=
          match l with
          | .message _ _ msg _ =>
            (match codec.dec msg with | some m => m.1 = e | none => False)
          | _ => False
        let propE : Prop := (match l with | .interrupt => True | _ => False) ∧
          (match ctx.interrupt
              () with | .propose _ _ => True | .noop => False) ∧
          e = ctx.epoch
        let ret := RetiresAt st codec tr qy e
        (ret → n'.vproof.isNone = true) ∧
        (n.vproof.isSome = true ∧ ¬ ret → n'.vproof = n.vproof) ∧
        (¬ msgE ∧ ¬ propE ∧ ¬ ret → n'.vproof = n.vproof) ∧
        (propE ∧ n.vproof.isNone = true ∧ ¬ ret →
          match ctx.interrupt () with
          | .propose val pay => n'.vproof = some (pay, val, none)
          | .noop => True) ∧
        (msgE ∧ n'.vproof.isSome = true ∧ n.vproof.isNone = true →
          (privUnsealAt pcall0 codec priv checks e n'.vproof.get!.1).isSome =
            true) ∧
        (msgE ∧ n'.vproof.isSome = true ∧ n.vproof.isNone = true →
          let evt := EnumeratedNetwork.transitionEvent crypto tr.base
          match evt with
          | .message msg sigs =>
            (enteredOf pcall0 codec checks priv dest msg sigs).isSome = true ∧
            (enteredOf pcall0 codec checks priv dest msg sigs).get!.1 = e
          | _ => True)
    | .global _ => True := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    have hd : HonestAt st dest := h3
    have hn := h1.2.1 dest e hd
    refine ⟨h1.1 e, hn, ?_⟩
    obtain ⟨q, rfl, habs, hcase⟩ :=
      epochTr_cases_a pcall0 cparams crypto codec st dest ctx l abs qy e h2 hd
    have hqp := h2.2 q rfl
    simp only at hqp
    obtain ⟨hpm, hpe, -⟩ :=
      priv_unseal_matches pcall0 cparams crypto codec st dest _ q
        ctx.checks e h1 hqp
    obtain ⟨_, hlen, -, hqv⟩ :=
        epoch_query pcall0 cparams crypto codec st dest _ q e h1 hqp
    have hvpe : AbstractEphemeralBroadcast.PrivateCallViewProofEquivalence
        (pcall0 (JoinProgram.codecAt codec e)).vproof :=
          hqv.2.2.2.2.2.2.2.2.2.2.2.1
    have hppe : AbstractEphemeralBroadcast.PrivateCallViewProofEquivalence
        (pcall0 (JoinProgram.codecAt codec e)).pproof :=
          hqv.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only
    rcases hcase with ⟨hb, hnr⟩ | ⟨hb, hr⟩
    · have hn' : epochNodeNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ (some q)
          dest (Dafny.IMap.get st.nodes[dest]!.get! e hn) e (h1.1 e) =
          Dafny.IMap.get st.nodes[dest]!.get! e hn := by
        simp only [epochNodeNext, hb]
      rw [hn']
      exact ⟨fun h => (hnr h.1).elim, fun _ => rfl, fun _ => rfl,
        fun h => (hnr (Or.inr (Or.inr ⟨rfl, h.1⟩))).elim, fun h =>
          (hnr (Or.inr (Or.inl h.1))).elim,
        fun h => (hnr (Or.inr (Or.inl h.1))).elim⟩
    · obtain ⟨_, -, hnodes⟩ := epoch_nodes st e h1
      have hdn := hnodes dest hd.1
      simp only [hd.2, ↓reduceIte] at hdn
      obtain ⟨hn2, hdn⟩ := hdn
      have hreq : dest < (epochSt st e (h1.1 e)).nodes.length ∧
          (epochSt st e (h1.1 e)).nodes[dest]!.isSome = true :=
            ⟨hlen ▸ hd.1, by rw [hdn]; rfl⟩
      have hT : epochTr pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ (some q) e =
          ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e)
              l, abs e⟩ := by
        rw
          [show epochTr pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ (some q) e =
          ⟨(epochTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
              (some q) e).base,
            (epochTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
                (some q) e).abs⟩
            from rfl, hb, habs]
      have hn' : epochNodeNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ (some q) dest
          (Dafny.IMap.get st.nodes[dest]!.get! e hn) e (h1.1 e) =
          AbstractEphemeralBroadcast.nextNodeLocal
            (pcall0 (JoinProgram.codecAt codec e)) crypto
            (JoinProgram.codecAt codec e)
            (AbstractEphemeralBroadcast.proxy
              (SlotMultiviewImplementation.contextMap q ctx e).unseal_
              (pcall0 (JoinProgram.codecAt codec e)) crypto
                (epochSt st e (h1.1 e))
              (Dafny.IMap.get st.nodes[dest]!.get! e hn))
            ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e)
                l, abs e⟩ := by
        simp only [epochNodeNext, AbstractEphemeralBroadcast.nextNode,
            hT, ↓reduceIte]
      rw [hn']
      have R := round_node_step pcall0 crypto (JoinProgram.codecAt codec e)
        (epochSt st e (h1.1 e))
        ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l, abs e⟩
        (Dafny.IMap.get st.nodes[dest]!.get! e hn) trivial
      have V :=
        round_viewProof_step (pcall0 (JoinProgram.codecAt codec e)) crypto
        (JoinProgram.codecAt codec e)
        (AbstractEphemeralBroadcast.proxy
          (SlotMultiviewImplementation.contextMap q ctx e).unseal_
          (pcall0 (JoinProgram.codecAt codec e)) crypto (epochSt st e (h1.1 e))
          (Dafny.IMap.get st.nodes[dest]!.get! e hn))
        ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l, abs e⟩
          trivial
      simp only at R V
      obtain ⟨⟨A1, A2⟩, -, -⟩ := R
      obtain ⟨v1, v2, v3, v4⟩ := V
      by_cases hret : RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ (some q) e
      · have a1 := (A1 hret.2).1
        refine
          ⟨fun _ => a1, fun h => absurd hret h.2, fun h => absurd hret h.2.2,
          fun h => absurd hret h.2.2, fun h =>
            (is_some_is_none ⟨h.2.1, a1⟩).elim,
          fun h => (is_some_is_none ⟨h.2.1, a1⟩).elim⟩
      · have a1 := (A2 (fun h => hret ⟨hr, h⟩)).1
        generalize AbstractEphemeralBroadcast.nextNodeLocal
          (pcall0 (JoinProgram.codecAt codec e))
          crypto (JoinProgram.codecAt codec e)
          (AbstractEphemeralBroadcast.proxy
            (SlotMultiviewImplementation.contextMap q ctx e).unseal_
            (pcall0 (JoinProgram.codecAt codec e)) crypto
              (epochSt st e (h1.1 e))
            (Dafny.IMap.get st.nodes[dest]!.get! e hn))
          ⟨.local_ dest (SlotMultiviewImplementation.contextMap q ctx e) l,
              abs e⟩ = n' at a1
        rw [a1]
        refine ⟨fun h => absurd h hret, fun h => v1 h.1, fun ⟨hm, hp, _⟩ => ?_,
          fun ⟨hp, hnv, _⟩ => ?_,
          fun ⟨hm, hvs, hnv⟩ => ?_, fun ⟨hm, hvs, hnv⟩ => ?_⟩
        · cases l with
          | timeout t => exact v2 trivial
          | message c s msg presigs =>
            exfalso; rcases hr with h | h | ⟨-, h, -⟩
            · exact h
            · exact hm h
            · exact h
          | interrupt =>
            exfalso; rcases hr with h | h | ⟨-, -, h⟩
            · exact h
            · exact h
            · exact hp ⟨trivial, h⟩
        · cases l with
          | interrupt =>
            obtain ⟨-, hp', he⟩ := hp
            have hsz : dest < (epochSt st e (h1.1 e)).nodes.length := hreq.1
            revert hp'
            cases hi : ctx.interrupt () with
            | noop => intro hp'; exact hp'.elim
            | propose val pay =>
              intro _
              simp only [AbstractEphemeralBroadcast.nextNodeViewProof,
                EnumeratedNetwork.transitionEvent,
                AbstractEphemeralBroadcast.InterruptWakeTransitionOk]
              simp only [SlotMultiviewImplementation.contextMap,
                SlotMultiviewImplementation.interruptImpl, he, hi, ↓reduceIte]
              split_ifs with hw
              · rfl
              · subst he
                exact absurd ⟨trivial, hsz, hnv, Or.inl trivial⟩ hw
          | _ => exact hp.1.elim
        · rcases v3 ⟨hvs, hnv⟩ with ⟨-, hu, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩
          · rw [hpm]; exact hu
          · cases l with
            | interrupt => exact hm.elim
            | _ => exact hl.elim
          · cases l with
            | interrupt => exact hm.elim
            | _ => exact hl.elim
        · cases l with
          | message c s msg presigs =>
            simp only [EnumeratedNetwork.transitionEvent]
            cases hdec : codec.dec msg with
            | none => simp only [hdec] at hm
            | some m =>
              simp only [hdec] at hm
              have hent := v4 ⟨hvs, hnv, trivial⟩
              simp only [EnumeratedNetwork.transitionEvent] at hent
              have hcnd : Dafny.IMap.Mem (interpretPrivate st).extra m.1 ∧
                  (dest < (interpretPrivate st).nodes.length ∧
                    (interpretPrivate st).nodes[dest]!.isSome = true ∧
                    Dafny.IMap.Mem (interpretPrivate st).nodes[dest]!.get!
                      m.1) :=
                ⟨hm ▸ h1.1 e, hd.1, hd.2, hm ▸ hn⟩
              unfold enteredOf
              simp only [hdec]
              split
              next hc' =>
                subst hm
                have ev := hvpe (privUnsealQ pcall0 codec (interpretPrivate st)
                  ctx.checks m.1)
                  (SlotMultiviewImplementation.contextMap q ctx m.1).unseal_
                  (Dafny.IMap.get (interpretPrivate st).extra m.1 hc'.1).priv
                    dest msg
                  (EnumeratedNetwork.signMessages crypto presigs s) hpe
                have ep := hppe (privUnsealQ pcall0 codec (interpretPrivate st)
                  ctx.checks m.1)
                  (SlotMultiviewImplementation.contextMap q ctx m.1).unseal_
                  (Dafny.IMap.get (interpretPrivate st).extra m.1 hc'.1).priv
                    dest msg
                  (EnumeratedNetwork.signMessages crypto presigs s) hpe
                have eu : ∀ x, privUnsealQ pcall0 codec (interpretPrivate st)
                    ctx.checks m.1 x () =
                    (SlotMultiviewImplementation.contextMap q ctx m.1).unseal_ x
                      () := hpe
                simp only [pCallAt, ev, ep, eu]
                split_ifs with c1 c2
                · simp
                · simp
                · exfalso
                  rcases hent with hv | hp
                  · exact c1 ⟨hnv, hv⟩
                  · exact c2 ⟨hnv, hp⟩
              next hnc => exact absurd hcnd hnc
          | _ => exact hm.elim

theorem pi_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : PI st)
    (h5 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    PI (simNext pcall0 cparams crypto codec st tr qy) := by
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  have hpi := h4
  obtain ⟨ hfl, hcc, -, hce, hfe, hsp, hrr⟩ := h4
  have hsg :=
      good_step_is_early pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi h5
  obtain ⟨-, -, -, -, hho, hro⟩ := hsg
  have hmp :=
      context_merge_post pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi h5
  obtain ⟨-, s2, s3, -⟩ := step_nodes_shape pcall0 cparams crypto codec st tr qy
  have hloc :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => exact h3
    | local_ _ _ _ => trivial
  have hnode : ∀ (id : NodeID) (e : Nat),
      HonestAt (simNext pcall0 cparams crypto codec st tr qy) id →
      ∀ hn' : Dafny.IMap.Mem
        (simNext pcall0 cparams crypto codec st tr qy).nodes[id]!.get! e,
        let n' := Dafny.IMap.get
          (simNext pcall0 cparams crypto codec st tr qy).nodes[id]!.get! e hn'
        (n'.ccert.isSome = true → n'.vproof.isSome = true) ∧
        (n'.pcert.isSome = true → n'.vproof.isSome = true) ∧
        AbstractEphemeralBroadcast.CvoteIsFlagAt n' := by
    intro id e hid hn'
    have hid0 : id < st.nodes.length := s2 ▸ hid.1
    have hon : HonestAt st id := ⟨hid0, (s3 id hid0) ▸ hid.2⟩
    have hn := h1.2.1 id e hon
    obtain ⟨_, _, _, _, hk⟩ :=
        stepNode_at pcall0 cparams crypto codec st tr qy id e h1 hloc hon
    dsimp only
    rw [hk]
    have hce0 := hce id e hon hn
    have hfe0 := hfe id e hon hn
    have hrr0 := hrr id e hon hn
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => exact h3.elim
    | local_ dest ctx l =>
      by_cases hd : id = dest
      · subst hd
        obtain ⟨_, _, hnd⟩ :=
          epoch_stepNode_honest pcall0 cparams crypto codec st
          ⟨.local_ id ctx l, abs⟩ qy e h1 h2 h3 hrr hfl hho hro
        obtain ⟨E1, E2, E3, -, -, E6, -, -, -, E10, E11, E12, E13, -⟩ := hnd
        generalize epochNodeNext pcall0 cparams crypto codec st
          ⟨.local_ id ctx l, abs⟩ qy id
          (Dafny.IMap.get st.nodes[id]!.get! e hn) e _ =
            n' at E1 E2 E3 E6 E10 E11 E12 E13 ⊢
        generalize hgn : Dafny.IMap.get st.nodes[id]!.get! e hn = n at *
        by_cases hr : RetiresAt st codec ⟨.local_ id ctx l, abs⟩ qy e
        · obtain ⟨-, r2, r3, -, r5, r6⟩ := E1 hr
          rw [Option.isNone_iff_eq_none] at r2 r3
          refine ⟨by simp [r3], by simp [r2], fun hnr => ?_⟩
          have hcv : n.cvote = none := by
            cases hc : n.cvote with
            | none => rfl
            | some v => exact absurd (r6.2 (Or.inr (Or.inl (by simp [hc])))) hnr
          simp [r5, hcv, r2]
        · refine ⟨fun hc => ?_, fun hp => ?_, fun hnr => ?_⟩
          · rcases em_imp (fun h => E11 ⟨h, hr⟩)
                (fun h => E12 ⟨h, hr⟩) with r | r
            · exact r.2.2.2.2.2
            · rw [r] at hc
              have hv := hce0 hc
              rw [E13 ⟨hv, hr⟩]; exact hv
          · by_cases hp0 : n.pcert.isSome = true
            · rw [E3 ⟨hp0, hr⟩] at hp
              have hv := hfe0 hp
              rw [E13 ⟨hv, hr⟩]; exact hv
            · exact E10 ⟨hp, by simpa using hp0⟩
          · have hret := E2 hr
            have hn0 : ¬ n.retired = true := by rw [← hret]; exact hnr
            have hinv := hrr0 hn0
            rw [E6 hr]
            by_cases hp0 : n.pcert.isSome = true
            · have hpe := E3 ⟨hp0, hr⟩
              rw [hpe]
              have hnn : n.pcert.isNone = false := by
                cases hq : n.pcert <;> simp [hq] at hp0 ⊢
              simp only [hnn, Bool.false_eq_true, false_and, ↓reduceIte]
              exact hinv
            · have hpn : n.pcert = none := by simpa using hp0
              simp only [hpn, Option.isNone_none, true_and,
                AbstractEphemeralBroadcast.cvoteIsFlagAt_none (hrr0) hn0 hpn]
              rcases n'.pcert with _ | ⟨a, b⟩ <;> cases ctx.stop e <;> simp
      · obtain ⟨_, _, ho⟩ :=
          epoch_step_other_node pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy id e h1 hqm hon hd
        rw [ho]
        exact ⟨hce0, hfe0, hrr0⟩
  refine ⟨flags_next pcall0 cparams crypto codec st tr qy h1
      (good_step_is_early pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi h5),
    commits_next pcall0 cparams crypto codec st tr qy h1
      (good_step_is_early pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi h5)
        hcc,
    csendsAgree_next pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi
      (good_step_is_early pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi h5)
        hmp,
    fun id e hid hn' => (hnode id e hid hn').1, fun id e hid hn' =>
      (hnode id e hid hn').2.1,
    fun e he' => ?_, fun id e hid hn' => (hnode id e hid hn').2.2⟩
  rintro ⟨⟨hl', hnr'⟩, hs'⟩
  obtain ⟨h0, h0', S⟩ := send_step pcall0 cparams crypto codec st tr qy e h1
    (good_step_is_early pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi h5)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, -⟩ := S
  have hlo : RoundLeaderOk st e := by
    refine ⟨S1.1 hl', fun hr => ?_⟩
    by_cases hlr : RetiresAt st codec tr qy e ∧
        (match tr.base with
         | .local_ dest _ _ =>
            dest = AbstractSlotMultiview.leader (interpretParams st)
             st.nodes.length e
         | .global _ => False)
    · exact hnr' (S3 hlr hr)
    · exact hnr' ((S2 hlr).2 hr)
  have hnl : ¬ ((RetiresAt st codec tr qy e ∧
      (match tr.base with
       | .local_ dest _ _ =>
          dest = AbstractSlotMultiview.leader (interpretParams st)
           st.nodes.length e
       | .global _ => False)) ∧ RoundLeaderOk st e) := by
    rintro ⟨hlr, -⟩
    by_cases hs : (Dafny.IMap.get st.extra e h0).send.isSome = true
    · exact hnr' (S4 ⟨hlr, hlo, hs⟩)
    · have := S5 ⟨hlr, hlo, by simpa using hs⟩
      exact absurd hs' (by
        rw [Option.not_isSome_iff_eq_none]; exact
            Option.isNone_iff_eq_none.1 this)
  by_cases hs : (Dafny.IMap.get st.extra e h0).send.isSome = true
  · have hx := S6 ⟨hnl, hs⟩
    have := hsp e h0 ⟨hlo, hs⟩
    rw [← hx] at this
    exact this
  · rcases S7 ⟨hnl, by simpa using hs, hs'⟩ with ⟨-, -, hm⟩ | hno
    · obtain ⟨base, abs⟩ := tr
      cases base with
      | global g => exact hm.elim
      | local_ dest ctx l =>
        revert hm
        dsimp only
        cases ctx.interrupt () with
        | propose val pay => intro hm; rw [hm]; rfl
        | noop => exact False.elim
    · exact absurd hlo hno

end SlotMultiviewRestriction
