import Lib4.SlotMultiview.Flags
import Framework.Link.ParamsProof
import Framework.Linkaux.OkFrom

open Runtime (NodeID)
open ProtocolDefinitions (ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace SlotMultiviewRestriction

theorem depOf_same {P : Type} (priv priv' : Private P)
    (h1 : ∀ w : Nat, csend priv' w = csend priv w) : depOf priv' = depOf priv ∧
    decidedOf priv' = decidedOf priv := by
  have hc : ∀ w, CertifiedAt priv' w ↔ CertifiedAt priv w := by
    intro w; unfold CertifiedAt; rw [h1 w]
  have hdep : depOf priv' = depOf priv := by
    obtain ⟨i1, i2⟩ := depOf_is priv
    obtain ⟨i1', i2'⟩ := depOf_is priv'
    by_cases hs : (depOf priv).isSome = true
    · obtain ⟨c, m⟩ := i2 hs
      have hs' : (depOf priv').isSome = true :=
          i1'.2 (by obtain ⟨w, hw⟩ := i1.1 hs; exact ⟨w, (hc w).2 hw⟩)
      obtain ⟨c', m'⟩ := i2' hs'
      rw [opt_some_get_bang hs, opt_some_get_bang hs']
      congr 1
      rcases Nat.lt_trichotomy (depOf priv').get!
          (depOf priv).get! with h | h | h
      · exact absurd ((hc _).1 c') (m _ h)
      · exact h
      · exact absurd ((hc _).2 c) (m' _ h)
    · have hs' : (depOf priv').isSome = false := by
        cases hh : (depOf priv').isSome
        · rfl
        · obtain ⟨w, hw⟩ := i1'.1 hh
          exact absurd (i1.2 ⟨w, (hc w).1 hw⟩) hs
      simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hs hs'
      rw [hs, hs']
  refine ⟨hdep, ?_⟩
  unfold decidedOf
  simp only [hdep, h1]

theorem send_next_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (dest : NodeID) (ctx : SlotMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (qy : Option Query) (h1 : InvarAt st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st (.local_ dest ctx l) qy)
    (h3 : HonestDest st ⟨.local_ dest ctx l, abs⟩)
    (h4 : PI st)
    (h5 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st)
      (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy))
    (e : Nat) (h : Dafny.IMap.Mem st.extra e) :
    ∃ h' : Dafny.IMap.Mem (simNext pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy).extra e,
      let x := Dafny.IMap.get st.extra e h
      let x' := Dafny.IMap.get (simNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy).extra e h'
      (x.send.isSome = true → x'.send.isSome = true → x'.send.get!.1 =
          x.send.get!.1) ∧
      (¬ RetiringStep st ⟨.local_ dest ctx l, abs⟩ → x.send.isSome = true →
          x'.send = x.send) ∧
      (x.send.isNone = true ∧ x'.send.isSome = true →
        (l = .interrupt ∧ e = ctx.epoch ∧
          ∃ val pay, ctx.interrupt () = .propose val pay ∧
            x'.send = some (val, some pay)) ∨
        (∃ pf : ViewProof,
          (privUnsealAt pcall0 codec (interpretPrivate st) ctx.checks e
              pf).isSome = true ∧
          x'.send = some ((privUnsealAt pcall0 codec (interpretPrivate st)
            ctx.checks e pf).get!.1, none))) := by
  obtain ⟨-, -, -, -, hheld, hret⟩ :=
    good_step_is pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy h1 h2 h3 h4 h5
  obtain ⟨he', hx⟩ := step_extra_local pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy e trivial h
  obtain ⟨_, c⟩ := epoch_step_extra_honest pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ qy e h1 h2 h3 hheld hret
  obtain ⟨-, keep, lretA, -, -, new, -⟩ := c
  refine ⟨he', ?_⟩
  dsimp only
  rw [hx]
  refine ⟨fun hs hs' => ?_, fun hr hs => keep ⟨fun hl => hr hl.1.2, hs⟩,
      fun hn => ?_⟩
  · by_cases hl : RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e ∧
        dest = AbstractSlotMultiview.leader (interpretParams st)
          st.nodes.length e ∧
        RoundLeaderOk st e
    · rcases lretA hl with hn | ⟨-, hv⟩
      · exact absurd hs' (by simpa using hn)
      · rw [hv]; rfl
    · rw [keep ⟨hl, hs⟩]
  · rcases new hn with ⟨⟨a, b, c⟩, d⟩ | ⟨-, pf, hp, hv⟩
    · left
      cases l with
      | interrupt =>
        refine ⟨rfl, c, ?_⟩
        revert b d
        cases ctx.interrupt () with
        | propose val pay => intro _ d; exact ⟨val, pay, rfl, d⟩
        | noop => intro b; exact b.elim
      | _ => exact a.elim
    · exact Or.inr ⟨pf, hp, hv⟩

theorem props_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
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
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let apcall := interpretPrivateCall pcall0 codec
    let props' := propsOf st'.extra
    match tr.base with
    | .local_ _ ctx _ =>
      let kept := if RetiringStep st tr then {p
                                               | p ∈ propsOf st.extra ∧ p ∈ props'}
        else propsOf st.extra
      kept ∪
          {p | p ∈ props' ∧
            AbstractSlotMultiview.PropAdmitted apcall (interpretPrivate st)
              p ctx.checks} =
        props'
    | .global _ => True := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    dsimp only
    have hvi : AbstractSlotMultiview.ValidContextInterrupt
        (interpretPrivateCall pcall0 codec) (interpretPrivate st)
          (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) :=
      h5.2.2.1
    have hsn := send_next_local pcall0 cparams crypto codec st dest ctx l abs
        qy h1 h2 h3 h4 h5
    have hold_in : ∀ p, ¬ RetiringStep st ⟨.local_ dest ctx l, abs⟩ →
        p ∈ propsOf st.extra →
        p ∈ propsOf
          (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy).extra := by
      rintro ⟨e, v⟩ hr ⟨h, hs, hv⟩
      obtain ⟨he', -, keep, -⟩ := hsn e h
      exact ⟨he', by rw [keep hr hs]; exact ⟨hs, hv⟩⟩
    ext ⟨e, v⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (hk | ⟨hv', -⟩)
      · split at hk
        · exact hk.2
        · rename_i hr; exact hold_in _ hr hk
      · exact hv'
    · intro hv
      obtain ⟨h', hs', hv'⟩ := hv
      by_cases hold : (e, v) ∈ propsOf st.extra
      · left
        split
        · exact ⟨hold, h', hs', hv'⟩
        · exact hold
      · right
        refine ⟨⟨h', hs', hv'⟩, ?_⟩
        have he := h1.1 e
        obtain ⟨he'', vkeep, -, xnew⟩ := hsn e he
        have hx' : Dafny.IMap.get (simNext pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ qy).extra e h' =
              Dafny.IMap.get (simNext pcall0 cparams
            crypto codec st ⟨.local_ dest ctx l, abs⟩ qy).extra e he'' := rfl
        rw [hx'] at hs' hv'
        by_cases hxs : (Dafny.IMap.get st.extra e he).send.isSome = true
        · rw [vkeep hxs hs'] at hv'
          exact absurd ⟨he, hxs, hv'⟩ hold
        · rcases xnew
              ⟨by simpa using hxs, hs'⟩ with ⟨hl, hep, hpr⟩ | ⟨pf, hpu, hv⟩
          · obtain ⟨val, pay, hi, hv⟩ := hpr
            simp only [AbstractSlotMultiview.ValidContextInterrupt, aTr, hi]
                at hvi
            rw [hv] at hv'
            simp only [Option.get!_some] at hv'
            subst hv' hep
            exact ⟨pay, hvi⟩
          · rw [hv] at hv'
            simp only [Option.get!_some] at hv'
            subst hv'
            exact ⟨pf, hpu, rfl⟩

theorem decided_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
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
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let priv' := interpretPrivate st'
    AbstractSlotMultiview.nextDecided (interpretPrivateCall pcall0 codec)
        (aState codec st) (aTr pcall0 cparams crypto codec st tr qy) =
      decidedOf priv' := by
  dsimp only
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  unfold AbstractSlotMultiview.nextDecided
  have hpi := h4
  have hcs := h5
  obtain ⟨ -, -, hag, -, -, -, -⟩ := h4
  have hsg := good_step_is pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi hcs
  have hpi' := pi_next pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi hcs
  obtain ⟨hfl', -, hag', -, -, -, -⟩ := id hpi'
  have hcsn := fun w => csend_next pcall0 cparams crypto codec st tr qy w h1 hsg
  have hd : (aState codec st).extra.decided = decidedOf (interpretPrivate st) :=
      rfl
  rw [hd]
  by_cases hdec : (decidedOf (interpretPrivate st)).isSome = true
  · rw [ite_eq_left hdec]
    obtain ⟨i1, i2⟩ := depOf_is (interpretPrivate st)
    have hdep : (depOf (interpretPrivate st)).isSome = true := by
      by_contra hh
      unfold decidedOf at hdec
      simp only [hh, ↓reduceIte] at hdec
      exact absurd hdec (by simp)
    obtain ⟨hcw, -⟩ := i2 hdep
    have e1 := decided_is_csend (interpretPrivate st) _ hag hcw
    have e2 := (hcsn (depOf (interpretPrivate st)).get!)
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => exact h3.elim
    | local_ dest ctx l =>
      simp only at e2
      have e3 := e2.1 hcw
      have e4 := decided_is_csend
        (interpretPrivate (simNext pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy)) _ hag' (by rw [e3]; exact hcw)
      rw [e4, e3, e1]
  · rw [ite_eq_right hdec]
    have hnone : decidedOf (interpretPrivate st) = none := by simpa using hdec
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => exact h3.elim
    | local_ dest ctx l =>
      have hdep' : ∀ (p : Private P), (decidedOf p).isSome = true →
          (depOf p).isSome = true := by
        intro p hp
        by_contra hh
        unfold decidedOf at hp
        simp only [hh, ↓reduceIte] at hp
        exact absurd hp (by simp)
      by_cases hl : ∃ c s msg presigs, l = .message c s msg presigs
      · obtain ⟨c, s, msg, presigs, rfl⟩ := hl
        by_cases hd' : (decidedOf (interpretPrivate
            (simNext pcall0 cparams crypto codec st
            ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy))).isSome =
            true
        · obtain ⟨-, i2⟩ := depOf_is (interpretPrivate
              (simNext pcall0 cparams crypto codec st
              ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy))
          obtain ⟨hcw, -⟩ := i2 (hdep' _ hd')
          have e1 := decided_is_csend (interpretPrivate
              (simNext pcall0 cparams crypto codec st
              ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy)) _ hag' hcw
          have hpr := nextPriv_is pcall0 cparams crypto codec st
              ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy h1 hqm h3
          have hc : (match (⟨.local_ dest ctx (.message c s msg presigs), abs⟩ :
                Transition P Nonce).base with
              | .local_ _ _ (.message _ _ _ _) => True | _ => False) ∧
              ∃ v : ProtocolDefinitions.ViewValue, (∃ w : Nat,
                (interpretPrivateCall pcall0 codec).certified
                  (AbstractSlotMultiview.nextPriv (interpretPrivateCall pcall0 codec)
                    (aState codec st) (aTr pcall0 cparams crypto codec st
                    ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy)) w =
                some v) ∧
              (v.isSome = true → v.get! ∈ AbstractSlotMultiview.propVals
                (AbstractSlotMultiview.nextProps
                (interpretPrivateCall pcall0 codec) (aState codec st)
                (aTr pcall0 cparams crypto codec st
                  ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy))) := by
            refine ⟨trivial, (decidedOf (interpretPrivate
                (simNext pcall0 cparams crypto codec st
                ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy))).get!,
                ⟨(depOf (interpretPrivate
                (simNext pcall0 cparams crypto codec st
                ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy))).get!,
                ?_⟩, fun hv => ?_⟩
            · rw [hpr]
              show csend (interpretPrivate (simNext pcall0 cparams crypto codec st
                  ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy)) _ = _
              rw [← e1]
              exact opt_some_get_bang hd'
            · unfold AbstractSlotMultiview.nextProps
              have hv' := props_next pcall0 cparams crypto codec st
                ⟨.local_ dest ctx (.message c s msg presigs), abs⟩
                qy h1 h2 h3 hpi hcs
              simp only at hv'
              have hinv' := step_invar pcall0 cparams crypto codec st _ qy h1 hqm
              obtain ⟨y1, y2⟩ := csend_is_proposal _ _ (hinv'.1 _) hfl' hcw
              suffices hin : _ ∈ AbstractSlotMultiview.propVals (propsOf
                  (simNext pcall0 cparams crypto codec st
                  ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy).extra) by
                rw [← hv'] at hin; exact hin
              refine ⟨(depOf (interpretPrivate
                  (simNext pcall0 cparams crypto codec st
                  ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy))).get!,
                  hinv'.1 _, y1, ?_⟩
              rw [e1, y2] at hv ⊢
              simp only [Option.get!_some] at hv ⊢
              exact opt_some_get_bang hv
          refine (dite_eq_left_of_eq_true (eq_true hc)).trans ?_
          obtain ⟨⟨w, hw⟩, -⟩ := Classical.choose_spec hc.2
          generalize Classical.choose hc.2 = v at hw ⊢
          rw [hpr] at hw
          have hw' : csend (interpretPrivate (simNext pcall0 cparams crypto codec st
              ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy)) w =
              some v := hw
          rw [decided_is_csend _ w hag' (by rw [hw']; rfl), hw']
        · have hn' : decidedOf (interpretPrivate
              (simNext pcall0 cparams crypto codec st
              ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy)) =
              none := by simpa using hd'
          rw [hn']
          refine dite_eq_right_of_eq_false (eq_false ?_)
          rintro ⟨-, v, ⟨w, hw⟩, -⟩
          rw [nextPriv_is pcall0 cparams crypto codec st _ qy h1 hqm h3] at hw
          have hw' : csend (interpretPrivate (simNext pcall0 cparams crypto codec st
              ⟨.local_ dest ctx (.message c s msg presigs), abs⟩ qy)) w =
              some v := hw
          rw [decided_is_csend _ w hag' (by rw [hw']; rfl), hw'] at hn'
          exact absurd hn' (by simp)
      · have hsame : ∀ w, csend (interpretPrivate
            (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy)) w = csend (interpretPrivate st) w := by
          intro w
          have := (hcsn w).2
          apply this
          intro hm
          cases l with
          | message c s msg presigs => exact hl ⟨c, s, msg, presigs, rfl⟩
          | _ => exact hm.elim
        rw [(depOf_same _ _ hsame).2, hnone]
        refine dite_eq_right_of_eq_false (eq_false ?_)
        intro hh
        cases l with
        | message c s msg presigs => exact hl ⟨c, s, msg, presigs, rfl⟩
        | _ => exact hh.1.elim

theorem transition_honest {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr) (hpi : PI st)
    (hcs : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    PI st' ∧
    interpretExtraAt st' =
      AbstractSlotMultiview.nextBase ((interpretPrivateCall pcall0) codec)
        crypto codec (aState codec st)
        (aTr pcall0 cparams crypto codec st tr qy) := by
  dsimp only
  refine ⟨pi_next pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi hcs, ?_⟩
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  obtain ⟨hp1, -⟩ := leaders_step pcall0 cparams crypto codec st tr qy h1
  obtain ⟨-, -, -, -, a3, a4⟩ := ast_facts codec st
  have hprv := nextPriv_is pcall0 cparams crypto codec st tr qy h1 hqm h3
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    have hd : HonestAt st dest := h3
    have hda : dest < (aState codec st).nodes.length ∧
        (aState codec st).nodes[dest]!.isSome = true := by
      refine
          ⟨by rw
               [show (aState codec st).nodes.length = st.nodes.length from a3];
               exact hd.1, ?_⟩
      rw
        [show aState codec st = ProofBuilder.semiInterpretStateExtra
          codec interpretExtra
        interpretNode st from rfl, a4 dest hd.1, hd.2]
      rfl
    rw [AbstractSlotMultiview.nextBase_old]
    simp only [aTr]
    rw [ite_eq_right (not_not.2 hda)]
    unfold AbstractSlotMultiview.nextExtra
    dsimp only
    unfold interpretExtraAt
    dsimp only
    congr 1
    · exact hprv.symm
    · exact (decided_next pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy h1 h2 h3 hpi hcs).symm
    · exact (pfs_next pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy h1 h2 h3 hpi hcs).symm
    · exact sent_next pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy h1 h2 h3 hpi hcs
    · exact unstable_next pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy h1 h2 h3 hpi hcs
    · exact deadlines_next pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy h1 h2 h3 hpi hcs
    · exact (props_next pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy h1 h2 h3 hpi hcs).symm

theorem same_extra {P : Type} (st st' : State P)
    (h1 : ∀ e, Dafny.IMap.Mem st'.extra e ↔ Dafny.IMap.Mem st.extra e)
    (h2 : ∀ (e : Nat) (h : Dafny.IMap.Mem st.extra e),
      st'.extra e = some (Dafny.IMap.get st.extra e h)) :
    st'.extra = st.extra := by
  funext e
  by_cases h : Dafny.IMap.Mem st.extra e
  · rw [h2 e h, ← Dafny.IMap.get_eq]
  · have h' : ¬ Dafny.IMap.Mem st'.extra e := fun h' => h ((h1 e).1 h')
    unfold Dafny.IMap.Mem at h h'
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at h h'
    rw [h, h']

theorem interpretExtraAt_congr {P : Type} (s1 s2 : State P)
    (he : s1.extra = s2.extra)
    (hn : s1.nodes = s2.nodes) : interpretExtraAt s1 = interpretExtraAt s2 := by
  obtain ⟨a1, b1, c1, d1, e1⟩ := s1
  obtain ⟨a2, b2, c2, d2, e2⟩ := s2
  simp only at he hn
  subst he hn
  rfl

theorem pi_congr {P : Type} (s1 s2 : State P) (he : s1.extra = s2.extra)
    (hn : s1.nodes = s2.nodes) : PI s1 ↔ PI s2 := by
  obtain ⟨a1, b1, c1, d1, e1⟩ := s1
  obtain ⟨a2, b2, c2, d2, e2⟩ := s2
  simp only at he hn
  subst he hn
  exact Iff.rfl

theorem transition_global {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st)
    (h2 : match tr.base with | .global _ => True | .local_ _ _ _ => False)
    (h3 : QueryMatchesDest st tr qy) (hpi : PI st) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    PI st' ∧
    interpretExtraAt st' =
      AbstractSlotMultiview.nextBase ((interpretPrivateCall pcall0) codec)
        crypto codec (aState codec st)
        (aTr pcall0 cparams crypto codec st tr qy) := by
  dsimp only
  obtain ⟨base, abs⟩ := tr
  cases base with
  | local_ _ _ _ => exact h2.elim
  | global g =>
    obtain ⟨s1, sfroz, s3⟩ :=
        step_extra pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy
    obtain ⟨-, -, -, sn⟩ :=
        step_nodes_shape pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy
    have hn :
        (simNext pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy).nodes =
        st.nodes := sn trivial
    have hax : (aState codec st).extra = interpretExtraAt st := rfl
    have hx : ¬ FrozenTick pcall0 cparams crypto codec st
        (⟨.global g, abs⟩ : Transition P Nonce) →
        ∀ e (h : Dafny.IMap.Mem st.extra e)
        (h' : Dafny.IMap.Mem
            (simNext pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy).extra
            e),
        Dafny.IMap.get
          (simNext pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy).extra e
          h' = Dafny.IMap.get st.extra e h := by
      intro hf e h h'
      have hsh := (epochTr_shape pcall0 cparams crypto codec st
          ⟨.global g, abs⟩ qy e h3).2.1
      have habs := (epochTr_shape pcall0 cparams crypto codec st
          ⟨.global g, abs⟩ qy e h3).1
      have := Dafny.IMap.get_eq _ e h'
      rw [s3 hf e h] at this
      rw [← Option.some.inj this]
      simp only at hsh habs
      cases g with
      | noop => simp only [epochExtraNext]; rw [hsh]
      | tick =>
        simp only [epochExtraNext]; rw [hsh]
        simp only [AbstractEphemeralBroadcast.nextBase_old, hsh]
        rfl
      | stabilize =>
        simp only [epochExtraNext]; rw [hsh]
        simp only [AbstractEphemeralBroadcast.nextBase_old, hsh]
        rfl
    have hsame :
        (simNext pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy).extra =
        st.extra := by
      by_cases hf : FrozenTick pcall0 cparams crypto codec st
          (⟨.global g, abs⟩ : Transition P Nonce)
      · rw [sfroz hf]
      · apply same_extra st
            (simNext pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy) s1
        intro e h
        have h' := (s1 e).2 h
        rw [Dafny.IMap.get_eq _ e h', hx hf e h h']
    refine ⟨(pi_congr _ _ hsame hn).2 hpi, ?_⟩
    rw [interpretExtraAt_congr _ _ hsame hn, AbstractSlotMultiview.nextBase_old]
    exact hax.symm

theorem transition_byzantine {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st)
    (h2 : (match tr.base with | .local_ _ _ _ => True | .global _ => False) ∧
        ¬ HonestDest st tr)
    (h3 : QueryMatchesDest st tr qy) (hpi : PI st) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    PI st' ∧
    interpretExtraAt st' =
      AbstractSlotMultiview.nextBase ((interpretPrivateCall pcall0) codec)
        crypto codec (aState codec st)
        (aTr pcall0 cparams crypto codec st tr qy) := by
  dsimp only
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h2.1.elim
  | local_ dest ctx l =>
    obtain ⟨-, hnd⟩ := h2
    have hnd' : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :=
        hnd
    obtain ⟨s1, -, s3⟩ :=
        step_extra pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy
    obtain ⟨-, s2, s3', -⟩ := step_nodes_shape pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy
    have hf : ¬ FrozenTick pcall0 cparams crypto codec st
        (⟨.local_ dest ctx l, abs⟩ : Transition P Nonce) := by simp [FrozenTick]
    have hbase : ∀ k, (∃ c l', (epochTr pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy k).base = .local_ dest c l') ∨
          (epochTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy
            k).base = .global .noop := by
      intro k
      have hsh := (epochTr_shape pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy k h3).2.2
      simp only at hsh
      rw [hsh]
      unfold epochBaseAt
      cases l with
      | timeout t => exact Or.inl ⟨_, _, rfl⟩
      | message c s msg presigs =>
        cases hdec : codec.dec msg with
        | none => simp only [hdec]; exact Or.inr trivial
        | some m =>
          simp only [hdec]
          split_ifs
          · exact Or.inl ⟨_, _, rfl⟩
          · exact Or.inr rfl
      | interrupt =>
        simp only
        split_ifs
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr rfl
    have hext :
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).extra = st.extra := by
      apply same_extra st
          (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)
          s1
      intro k h
      rw [s3 hf k h]
      congr 1
      unfold epochExtraNext
      rcases hbase k with ⟨c, l', hb⟩ | hb
      · simp only [hb]
        rw [AbstractEphemeralBroadcast.nextBase_old]
        simp only [hb]
        obtain ⟨_, hlen, hnodes⟩ := epoch_nodes st k h1
        have hns : ¬ (dest < (epochSt st k h).nodes.length ∧
            (epochSt st k h).nodes[dest]!.isSome = true) := by
          rintro ⟨a, b⟩
          have ha : dest < st.nodes.length := hlen ▸ a
          have := hnodes dest ha
          split at this
          · exact hnd' ⟨ha, by assumption⟩
          · rw [this] at b; simp at b
        rw [ite_eq_left hns]
        rfl
      · simp only [hb]
    have hnodes :
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).nodes = st.nodes := by
      apply list_ext_bang _ _ s2
      intro id hid
      have hid0 : id < st.nodes.length := s2 ▸ hid
      have hss := s3' id hid0
      cases hs : st.nodes[id]!.isSome
      · rw [hs] at hss
        have n1 :
            (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy).nodes[id]! = none :=
            Option.not_isSome_iff_eq_none.1 (by rw [hss]; simp)
        have n2 : st.nodes[id]! = none :=
            Option.not_isSome_iff_eq_none.1 (by rw [hs]; simp)
        rw [n1, n2]
      · rw [hs] at hss
        have hon : HonestAt st id := ⟨hid0, hs⟩
        have hne : id ≠ dest := fun h => hnd' (h ▸ ⟨hid0, hs⟩)
        rw [opt_some_get_bang hss, opt_some_get_bang hs]
        congr 1
        funext e
        obtain ⟨-, -, k3, k4⟩ := stepNode_key pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ qy id e trivial hon
        by_cases hm : Dafny.IMap.Mem st.nodes[id]!.get! e
        · have hm' := k3.2 ⟨h1.1 e, hm⟩
          obtain ⟨_, _, ho⟩ :=
              epoch_step_other_node pcall0 cparams crypto codec st
              ⟨.local_ dest ctx l, abs⟩ qy id e h1 h3 hon hne
          rw [opt_some_get_bang hm', k4 (h1.1 e) hm, ho,
              Dafny.IMap.get_eq _ e hm]
        · have hm' : ¬ Dafny.IMap.Mem
              (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
              qy).nodes[id]!.get! e := fun h => hm (k3.1 h).2
          unfold Dafny.IMap.Mem at hm hm'
          simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
              Option.isNone_iff_eq_none] at hm hm'
          rw [hm, hm']
    refine ⟨(pi_congr _ _ hext hnodes).2 hpi, ?_⟩
    rw [interpretExtraAt_congr _ _ hext hnodes]
    obtain ⟨-, -, -, -, a3, a4⟩ := ast_facts codec st
    rw [AbstractSlotMultiview.nextBase_old]
    simp only [aTr]
    symm
    apply ite_eq_left
    rintro ⟨ha, hb⟩
    have ha' : dest < st.nodes.length := by
      rw [show (aState codec st).nodes.length = st.nodes.length from a3]
          at ha; exact ha
    rw
      [show aState codec st = ProofBuilder.semiInterpretStateExtra
        codec interpretExtra
      interpretNode st from rfl, a4 dest ha'] at hb
    apply hnd'
    refine ⟨ha', ?_⟩
    revert hb
    cases st.nodes[dest]!.isSome <;> simp

theorem transition_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option SlotMultiviewAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx := ProofBuilder.treeOverNatVertex SlotMultiviewImplementation.pp spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx.ctx0 SlotMultiviewImplementation.context (Invar pcall0)
      interpretExtra interpretNode (interpretTransition pcall0 cparams)
      (vx.extra' crypto codec pcall0)
        (AbstractSlotMultiview.nextBase (interpretPrivateCall pcall0 codec)
          crypto codec) (vx.node' crypto codec pcall0)
      vx.Tickp (vx.Qyp crypto codec pcall0)
      (AbstractSlotMultiview.HonestContextStep
        (interpretPrivateCall pcall0 codec))
      st tr qy := by
  intro spec cparams vx h
  obtain ⟨⟨hinv, hpi⟩, hqv, hcs⟩ := h
  have h1 : InvarAt st := hinv
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy hqv
  suffices H : PI (simNext pcall0 cparams crypto codec st tr qy) ∧
      interpretExtraAt (simNext pcall0 cparams crypto codec st tr qy) =
      AbstractSlotMultiview.nextBase ((interpretPrivateCall pcall0) codec)
        crypto codec (aState codec st)
        (aTr pcall0 cparams crypto codec st tr qy) from
    ⟨⟨step_invar pcall0 cparams crypto codec st tr qy h1 hqm, H.1⟩, H.2⟩
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact transition_global pcall0 cparams crypto codec st _
                 qy h1 trivial hqm hpi
  | local_ dest ctx l =>
    by_cases hd : HonestDest st (⟨.local_ dest ctx l, abs⟩ : Transition P Nonce)
    · exact transition_honest pcall0 cparams crypto codec st _ qy h1 hqv hd hpi
        (honestContextStep_at pcall0 cparams crypto codec st _ qy hd hcs)
    · exact transition_byzantine pcall0 cparams crypto codec st _ qy h1
          ⟨trivial, hd⟩ hqm hpi

theorem epochBaseAt_local_dest {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (dest : NodeID) (ctx : SlotMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P)
    (qy : Option Query) (e : Nat) (d : NodeID)
    (c : EphemeralBroadcastAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (h : epochBaseAt pcall0 cparams crypto codec
      (⟨.local_ dest ctx l, abs⟩ : Transition P Nonce) qy e = .local_ d c l') :
    d = dest := by
  cases l <;> simp only [epochBaseAt] at h
  all_goals (repeat' split at h) <;> simp_all

theorem child_context_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (hpi : PI st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (hcs : AbstractSlotMultiview.HonestContextStep
      (interpretPrivateCall pcall0 codec) (aState codec st)
      (aTr pcall0 cparams crypto codec st tr qy))
    (e : Nat) (h : Dafny.IMap.Mem st.extra e) :
    AbstractEphemeralBroadcast.HonestContextStep (epochSt st e h)
      (epochTr pcall0 cparams crypto codec st tr qy e) := by
  unfold AbstractEphemeralBroadcast.HonestContextStep
    AbstractEphemeralBroadcast.ContextStep
  rcases hkb : (epochTr pcall0 cparams crypto codec st tr qy e).base with
    g | ⟨d, c, l'⟩
  · trivial
  rintro ⟨_, hn⟩
  obtain ⟨hdl, hds, -⟩ := honestNode_iff_get!.1 hn
  obtain ⟨_, hlen, hnodes⟩ := epoch_nodes st e h1
  have hdl' : d < st.nodes.length := hlen ▸ hdl
  have hd : HonestAt st d := by
    refine ⟨hdl', ?_⟩
    have := hnodes d hdl'
    split at this
    · assumption
    · rw [this] at hds; exact absurd hds (by simp)
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  have hsh := epochTr_shape pcall0 cparams crypto codec st tr qy e hqm
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    have :=
        hsh.2.1; simp only at this; rw [this] at hkb; exact absurd hkb (by simp)
  | local_ dest ctx l =>
  have hb := hsh.2.2
  simp only at hb
  rw [hb] at hkb
  have hdd := epochBaseAt_local_dest pcall0 cparams crypto codec dest ctx l abs
    qy e d c l' hkb
  subst hdd
  obtain ⟨q, rfl, habs, hcase⟩ :=
    epochTr_cases_a pcall0 cparams crypto codec st d ctx l abs qy e h2 hd
  rcases hcase with ⟨hb', -⟩ | ⟨hb', hr⟩
  · rw [hb] at hb'; rw [hb'] at hkb; exact absurd hkb (by simp)
  have hd' : HonestDest st (⟨.local_ d ctx l, abs⟩ : Transition P Nonce) := hd
  obtain ⟨-, -, -, -, hheld, hret⟩ :=
    good_step_is_early pcall0 cparams crypto codec st _ (some q) h1 h2 hd' hpi
      (honestContextStep_at pcall0 cparams crypto codec st _ _ hd' hcs)
  obtain ⟨hn0, hT, -, hdn, hgood, -⟩ :=
    epoch_reached_a pcall0 cparams crypto codec st d ctx l abs q e h1 h2 hd
      hheld hret hb' habs hr
  rw [hb] at hb'
  rw [hb'] at hkb
  simp only [EnumeratedNetwork.Transition.local_.injEq] at hkb
  obtain ⟨-, rfl, rfl⟩ := hkb
  refine ⟨hgood.1, hgood.2.1, fun node hn' => ?_⟩
  obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn'
  rw [hT]
  have := hgood.2.2
  rwa [show (epochSt st e h).nodes[d]!.get! =
    Dafny.IMap.get st.nodes[d]!.get! e hn0 by rw [hdn]; rfl]

theorem traversal {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Nat × M))
    (aparams : List (Option SlotMultiviewAPI.Parameters)) :
    Traverses pcall0 crypto codec aparams :=
  ⟨Orders.natNat_spec, side_query_relation,
    side_queryContextCompatible pcall0 crypto codec aparams,
    side_queryEquivalencePreserved (Nonce := Nonce) pcall0 crypto codec aparams,
    side_contextEquivalencePreserved (Nonce := Nonce) pcall0
      crypto codec aparams,
    side_queryValidCompatible pcall0 crypto codec,
    fun st => state_condition_at pcall0 crypto codec aparams st,
    fun st id evt qy => query_condition_at pcall0 crypto codec
      aparams st id evt qy,
    fun st tr qy => transition_condition_at pcall0 crypto codec
      aparams st tr qy,
    fun st tr qy id => transition_node_condition_at pcall0 crypto codec
      aparams st tr qy id,
    fun atask st tr qy => transition_task_condition_at pcall0 crypto codec
      aparams atask st tr qy,
    fun st tr qy ⟨⟨hinv, hpi⟩, hqv, hcs⟩ e h =>
      child_context_step pcall0 (ProofBuilder.mapParams Function_.identity
        aparams) crypto codec st tr qy hinv hpi hqv hcs e h⟩

noncomputable def proof {M P Nonce : Type} :
    ProofBuilder.Edge Nonce (Nat × Nat) (sig (PrePrivateCall M P) P (Message M))
    (AbstractSlotMultiview.sig
        (Codec.Bytes (Nat × M) → AbstractSlotMultiview.PrivateCall (Private P))
        (Private P) (Message M)) :=
  let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
    (Nonce := Nonce)
  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.Agree
            (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters))
          SlotMultiviewImplementation.pp,
        vx :=
          ProofBuilder.treeOverNatVertex SlotMultiviewImplementation.pp spec },
    aspec := AbstractSlotMultiview.proofSpec,
    apcall := interpretPrivateCall,
    prog := SlotMultiviewImplementation.edge,
    cContextStep := ProofBuilder.treeOverNatContextStep spec
      AbstractEphemeralBroadcast.contextStep,
    aContextStep := AbstractSlotMultiview.contextStep }

theorem param_refinement {M P Nonce : Type}
    (params : List (Option SlotMultiviewAPI.Parameters))
    (h1 : (proof (M := M) (P := P) (Nonce := Nonce)).aspec.ParamsOk params) :
    (proof (M := M) (P := P) (Nonce := Nonce)).cspec.ParamsOk
      (ProofBuilder.mapParams (proof (M := M) (P := P) (Nonce := Nonce)).prog.pp
        params) := by
  intro k
  obtain ⟨pub, hpub⟩ := h1
  show ProofBuilder.Params.Agree
    (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters)
    (JoinNetwork.computeParams
      (ProofBuilder.mapParams Function_.identity params)
      SlotMultiviewImplementation.pp k)
  refine ⟨{ leader0 := pub.leader0, view := k }, fun i p hp => ?_⟩
  obtain ⟨a, ha, rfl⟩ :=
      (ProofBuilder.Params.honestNode_computeParams_identity _ k params i p).1
      hp
  exact EphemeralBroadcastAPI.PublicParameters.ext
    (congrArg SlotMultiviewAPI.PublicParameters.leader0 (hpub i a ha)) rfl

theorem proof_ok {M P Nonce : Type} [DecidableEq M] :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params _
  exact ⟨param_refinement params, traversal pcall crypto codec params⟩

theorem proof_from {M P Nonce : Type} [DecidableEq M] :
    ProofBuilderImplementation.EdgeFrom ProofBuilder.Params.UI
      (fun dir => ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir)
          SlotMultiviewImplementation.pp)
      (proof (M := M) (P := P) (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ _ => trivial, fun _ _ h =>
      SlotMultiviewImplementation.pp_ui h⟩

end SlotMultiviewRestriction
