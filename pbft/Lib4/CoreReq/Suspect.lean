import Lib4.CoreReq.Gossip

open Runtime (NodeID Time)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace CoreReqRemoveNetwork

def SuspectDone {Nonce : Type} (st : AbstractCoreReq.State)
    (tr : AbstractCoreReq.Transition Nonce) (id : NodeID) : Prop :=
  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true ∧
  match tr.base with
  | .local_ dest ctx (.timeout ltime) =>
    dest = id ∧
    ltime ≤ st.time ∧
    (AbstractCoreReq.suspect st.nodes[id]!.get! st.extra.params
      st.nodes.length ctx.expected
      (if ltime > st.nodes[id]!.get!.time then
          ltime else st.nodes[id]!.get!.time)).suspected =
      st.nodes[id]!.get!.epoch + 1
  | _ => False

theorem suspect_fires {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (id : NodeID) (key : Key) (epoch : Nat)
    (h1 : Invar crypto addr codec cparams st)
    (h2 : SuspectActive st id key epoch)
    (h3 : match tr with
      | .local_ d _ (.timeout ltime) => d = id ∧ ltime ≤ st.sched.time
      | _ => False)
    (h4 : match tr with
      | .local_ _ ctx _ => key.2 = ctx.expected key.1
      | .global _ => True)
    (h5 : match tr with
      | .local_ _ _ (.timeout ltime) =>
          ltime ≥ suspectDeadline st.nodes[id]!.get! key
      | _ => True) :
    SuspectDone (aState codec cparams st)
        (aTrans crypto addr codec cparams st tr) id := by
  rcases tr with g | ⟨d, ctx, l⟩
  · exact h3.elim
  cases l with
  | interrupt => exact h3.elim
  | message _ _ _ _ => exact h3.elim
  | timeout ltime =>
  obtain ⟨hd, hle⟩ := h3
  subst hd
  obtain ⟨-, hil, his, -, hsus, hkh, hks⟩ := h2
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st d ctx (.timeout ltime)
  have hA := a_nodeAt codec cparams st d
  have hinv := h1.nodes d ⟨hil, his⟩
  unfold SuspectDone
  simp only [hb]
  refine
      ⟨by rw [hA.1]; exact hil, by rw [hA.2.1 hil]; exact his, trivial, hle, ?_⟩
  rw [hA.2.2 ⟨hil, his⟩,
      ← interp_suspect codec st.nodes[d]!.get!
        (aState codec cparams st).extra.params
    (aState codec cparams st).nodes.length ctx.expected
    (if ltime > (interpretNodeHelper codec st.nodes[d]!.get!).time then ltime
      else (interpretNodeHelper codec st.nodes[d]!.get!).time)
    ⟨hinv.vduration, by rw [hA.1]; exact hinv.size⟩]
  show (CoreReqImplementation.suspect st.nodes[d]!.get! ctx.expected
    (if ltime > st.nodes[d]!.get!.time then
        ltime else st.nodes[d]!.get!.time)).suspected =
    st.nodes[d]!.get!.epoch + 1
  unfold CoreReqImplementation.suspect
  have hov : (CoreReqImplementation.overdue st.nodes[d]!.get! ctx.expected
      (if ltime > st.nodes[d]!.get!.time then
          ltime else st.nodes[d]!.get!.time) &&
      decide (st.nodes[d]!.get!.epoch + 1 > st.nodes[d]!.get!.suspected)) =
        true := by
    rw [Bool.and_eq_true, CoreReqImplementation.overdue, KeyMap.any_toList,
      decide_eq_true_eq]
    refine ⟨⟨key, _, KeyMap.get?_eq_some_get! _ _ (by simpa using hkh), ?_⟩,
      by omega⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨(KeyMap.mem_iff_contains _ _).1 hks, h4⟩, ?_⟩
    have h5' : ltime ≥ suspectDeadline st.nodes[d]!.get! key := h5
    simp only [suspectDeadline] at h5'
    unfold Time at *
    split_ifs <;> omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true hov)]

noncomputable def p9McSuspF (T : Nat) (id : NodeID) (t : Nat)
    (m : Prop) [Decidable m] (D : Nat) : (Nat × Nat) × EnumeratedNetwork.Task :=
  if t < T then ((1, T - t), .tickF)
  else if ¬ m then ((0, T + 3), .timeoutF id)
  else if D < T then ((0, T - D + 2), .timeoutF id)
  else if D < t then ((0, 1), .timeoutF id)
  else ((0, 2), .tickF)

theorem p9_mc_suspectMeasure_f (st : State)
    (id : NodeID) (key : Key)
    (epoch : Nat) (h : SuspectActive st id key epoch) :
    suspectMeasure st id key epoch =
      p9McSuspF (suspectDeadline st.nodes[id]!.get! key) id st.sched.time
        (id ∈ st.sched.donet) (st.sched.donet.get! id) := by
  simp only [suspectMeasure, h, not_true_eq_false, ↓reduceIte, p9McSuspF]

theorem p9McSuspF_pos (T : Nat) (id : NodeID) (t : Nat) (m : Prop)
    [Decidable m] (D : Nat) :
    Orders.NatNat (0, 0) (p9McSuspF T id t m D).1 := by
  unfold p9McSuspF
  split_ifs
  · left; show 0 < 1; omega
  all_goals (right; refine ⟨rfl, ?_⟩; dsimp only; omega)

theorem suspect_task_k {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (id : NodeID) (key : Key) (epoch : Nat)
    (h1 : Invar crypto addr codec cparams st)
    (h2 : AbstractCoreReq.SuspectEnabled (aState codec cparams st)
      (aTrans crypto addr codec cparams st tr) id key epoch)
    (h3 : ¬ SuspectDone (aState codec cparams st)
        (aTrans crypto addr codec cparams st tr) id) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := suspectMeasure st id key epoch
    let (amu', ctask') := suspectMeasure st' id key epoch
    Orders.NatNat amu' amu ∨
      (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  intro st'
  rw [AbstractCoreReq.suspectEnabled_iff] at h2
  simp only [st']
  clear st'
  obtain ⟨hil, his, hep, hsus, hkh, hex, hst⟩ := h2
  have hA := a_nodeAt codec cparams st id
  rw [hA.1] at hil
  have his' : st.nodes[id]!.isSome = true := by rw [← hA.2.1 hil]; exact his
  rw [hA.2.2 ⟨hil, his'⟩] at hep hsus hkh
  have hep' : st.nodes[id]!.get!.epoch = epoch := hep
  have hsus' : st.nodes[id]!.get!.suspected ≤ st.nodes[id]!.get!.epoch := hsus
  have hkh' : key ∈ st.nodes[id]!.get!.held := (KeyMap.mem_toMap _ _).1 hkh
  have hinv := h1.nodes id ⟨hil, his'⟩
  have hks : key ∈ st.nodes[id]!.get!.since :=
      (hinv.replica key hkh').2.1
  have hSA : SuspectActive st id key epoch := ⟨hst, hil, his',
        hep', by rw [hep'] at hsus'; rw [hep']; exact hsus', hkh', hks⟩
  obtain ⟨hl', hs', hnok, hpar, htmo, hoth⟩ :=
    node_step_facts crypto (addr := addr) codec cparams st tr id h1 ⟨hil, his'⟩
  have hTs : SuspectActive (nextSt crypto addr codec st tr) id key epoch →
      suspectDeadline (nextSt crypto addr codec st tr).nodes[id]!.get! key =
        suspectDeadline st.nodes[id]!.get! key := by
    intro hSA'
    have hep2 : (nextSt crypto addr codec st tr).nodes[id]!.get!.epoch =
        st.nodes[id]!.get!.epoch := by rw [hSA'.2.2.2.1, hep']
    have hsi : (nextSt crypto addr codec st tr).nodes[id]!.get!.since.get! key =
        st.nodes[id]!.get!.since.get! key := by
      rcases tr with g | ⟨d, ctx, l⟩
      · rw [hnok (fun h => h.1)]
      by_cases hok : d = id ∧ EnumeratedNetwork.TransitionOk st (.local_ d ctx l :
          Transition Nonce)
      · obtain ⟨hdh, hok'⟩ := hok
        have hb := mc_aTrans_base (addr := addr) crypto codec cparams st d ctx l
        simp only [hb] at hex
        have hex' : key ∉ ctx.executed := (hex hdh).2
        cases l with
        | timeout ltime =>
          have ht := htmo ⟨hdh, hok'⟩
          dsimp only at ht
          split at ht
          · rw [ht]
          · rw [ht.1, suspect_fields]
        | interrupt =>
          exact (((hoth ⟨⟨hdh, hok'⟩, by simp⟩).2.2 hep2).2 key
            ⟨hkh', hex', hSA'.2.2.2.2.2.1, hks⟩).2
        | message created s msg presigs =>
          exact (((hoth ⟨⟨hdh, hok'⟩, by simp⟩).2.2 hep2).2 key
            ⟨hkh', hex', hSA'.2.2.2.2.2.1, hks⟩).2
      · rw [hnok hok]
    simp only [suspectDeadline, CoreReqImplementation.bound,
        hsi, hpar, hep2]
  by_cases hSA' : SuspectActive (nextSt crypto addr codec st tr) id key epoch
  · rw [p9_mc_suspectMeasure_f st id key epoch hSA, p9_mc_suspectMeasure_f _ id
        key epoch hSA', hTs hSA']
    obtain ⟨-, htime, -, -, hdon, hdonT⟩ := net_step crypto (addr := addr) codec st tr
      h1.dir
    have hDle : id ∈ st.sched.donet → st.sched.donet.get! id ≤ st.sched.time :=
        h1.net.donet id
    have hfire : ∀ ctx ltime, tr = .local_ id ctx (.timeout ltime) →
        ltime ≤ st.sched.time →
        (id ∈ st.sched.donet → ltime > st.sched.donet.get! id) →
        ltime < suspectDeadline st.nodes[id]!.get! key := by
      intro ctx ltime htr hle _
      by_contra hge
      apply h3
      subst htr
      have hb := mc_aTrans_base (addr := addr) crypto codec cparams st id ctx (.timeout ltime)
      simp only [hb] at hex
      exact suspect_fires crypto (addr := addr) codec cparams st _ id key epoch h1 hSA
        ⟨rfl, hle⟩ (hex trivial).1 (Nat.le_of_not_lt hge)
    generalize suspectDeadline st.nodes[id]!.get! key = T at hfire ⊢
    have hFT : ∀ (D : Nat), ¬ SimpleNetwork.Fair .tickF st tr →
        (¬ id ∈ st.sched.donet ∨ D < st.sched.time) →
        (∀ ctx ltime, tr = .local_ id ctx (.timeout ltime) →
          ltime ≤ st.sched.time →
          (id ∈ st.sched.donet → ltime > st.sched.donet.get! id) → False) →
        True := fun _ _ _ _ => trivial
    clear hFT
    have hnfTO : (∀ ctx ltime, tr = .local_ id ctx (.timeout ltime) →
        ltime ≤ st.sched.time →
        (id ∈ st.sched.donet → ltime > st.sched.donet.get! id) → False) →
        (id ∈ st.sched.donet → st.sched.donet.get! id < st.sched.time) →
        ¬ SimpleNetwork.Fair (.timeoutF id) st tr := by
      intro hno hpre hf
      have := hf ⟨hil, hpre⟩
      rcases tr with g | ⟨d, ctx, l⟩
      · exact this
      · cases l with
        | timeout ltime =>
          obtain ⟨hd, hle, hgt⟩ := this
          exact hno ctx ltime (by rw [hd]) hle hgt
        | _ => exact this
    have hSame : (nextSt crypto addr codec st tr).sched.time = st.sched.time →
        (id ∈ (nextSt crypto addr codec st tr).sched.donet ↔ id ∈ st.sched.donet) →
        (id ∈ st.sched.donet → (nextSt crypto addr codec st tr).sched.donet.get! id =
            st.sched.donet.get! id) →
        ¬ SimpleNetwork.Fair .tickF st tr →
        (∀ ctx ltime, tr = .local_ id ctx (.timeout ltime) →
          ltime ≤ st.sched.time →
          (id ∈ st.sched.donet → ltime > st.sched.donet.get! id) → False) →
        Orders.NatNat (p9McSuspF T id (nextSt crypto addr codec st tr).sched.time
            (id ∈ (nextSt crypto addr codec st tr).sched.donet)
            ((nextSt crypto addr codec st tr).sched.donet.get! id)).1
          (p9McSuspF T id st.sched.time (id ∈ st.sched.donet)
              (st.sched.donet.get! id)).1 ∨
        (¬ SimpleNetwork.Fair
            (p9McSuspF T id st.sched.time (id ∈ st.sched.donet)
            (st.sched.donet.get! id)).2 st tr ∧
          (p9McSuspF T id st.sched.time (id ∈ st.sched.donet)
            (st.sched.donet.get! id)).1 =
            (p9McSuspF T id (nextSt crypto addr codec st tr).sched.time
              (id ∈ (nextSt crypto addr codec st tr).sched.donet)
              ((nextSt crypto addr codec st tr).sched.donet.get! id)).1 ∧
          (p9McSuspF T id st.sched.time (id ∈ st.sched.donet)
            (st.sched.donet.get! id)).2 =
            (p9McSuspF T id (nextSt crypto addr codec st tr).sched.time
              (id ∈ (nextSt crypto addr codec st tr).sched.donet)
              ((nextSt crypto addr codec st tr).sched.donet.get! id)).2) := by
      intro ht' hm1 hm2 hnT hno
      have hX : p9McSuspF T id (nextSt crypto addr codec st tr).sched.time
          (id ∈ (nextSt crypto addr codec st tr).sched.donet)
          ((nextSt crypto addr codec st tr).sched.donet.get! id) =
          p9McSuspF T id st.sched.time (id ∈ st.sched.donet)
            (st.sched.donet.get! id) := by
        rw [ht']
        by_cases hm : id ∈ st.sched.donet
        · have hm' := hm1.2 hm
          simp only [p9McSuspF, hm, hm', hm2 hm]
        · have hm' : id ∉ (nextSt crypto addr codec st tr).sched.donet :=
              fun h => hm (hm1.1 h)
          simp only [p9McSuspF, hm, hm', not_false_eq_true, ↓reduceIte]
      rw [hX]
      right
      refine ⟨?_, rfl, rfl⟩
      have hD := hDle
      unfold p9McSuspF
      split_ifs <;> first
        | exact hnT
        | (apply hnfTO hno; intro hm; first | (exfalso; contradiction) | assumption | mcomega)
    suffices hgoal :
            Orders.NatNat (p9McSuspF T id (nextSt crypto addr codec st tr).sched.time
            (id ∈ (nextSt crypto addr codec st tr).sched.donet)
            ((nextSt crypto addr codec st tr).sched.donet.get! id)).1
          (p9McSuspF T id st.sched.time (id ∈ st.sched.donet)
              (st.sched.donet.get! id)).1 ∨
        (¬ SimpleNetwork.Fair
            (p9McSuspF T id st.sched.time (id ∈ st.sched.donet)
            (st.sched.donet.get! id)).2 st tr ∧
          (p9McSuspF T id st.sched.time (id ∈ st.sched.donet)
            (st.sched.donet.get! id)).1 =
            (p9McSuspF T id (nextSt crypto addr codec st tr).sched.time
              (id ∈ (nextSt crypto addr codec st tr).sched.donet)
              ((nextSt crypto addr codec st tr).sched.donet.get! id)).1 ∧
          (p9McSuspF T id st.sched.time (id ∈ st.sched.donet)
            (st.sched.donet.get! id)).2 =
            (p9McSuspF T id (nextSt crypto addr codec st tr).sched.time
              (id ∈ (nextSt crypto addr codec st tr).sched.donet)
              ((nextSt crypto addr codec st tr).sched.donet.get! id)).2) by
      revert hgoal
      rcases p9McSuspF T id st.sched.time (id ∈ st.sched.donet)
          (st.sched.donet.get! id) with ⟨a, c⟩
      rcases p9McSuspF T id (nextSt crypto addr codec st tr).sched.time
        (id ∈ (nextSt crypto addr codec st tr).sched.donet)
        ((nextSt crypto addr codec st tr).sched.donet.get! id) with ⟨a', c'⟩
      exact fun h => h
    rcases tr with g | ⟨d, ctx, l⟩
    · have hd := hdon id (by simp)
      have hno :
          ∀ ctx ltime, (.global g : Transition Nonce) =
          .local_ id ctx (.timeout ltime) → ltime ≤ st.sched.time →
          (id ∈ st.sched.donet → ltime > st.sched.donet.get! id) → False :=
        fun _ _ h => by cases h
      by_cases htk : g = .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length
      · obtain ⟨rfl, htok⟩ := htk
        have ht' : (nextSt crypto addr codec st (.global .tick)).sched.time =
            st.sched.time + 1 := by rw [htime]; simp [htok]
        have hm : id ∈ st.sched.donet := (htok.2 id ⟨hst, hil⟩).1
        have hm' : id ∈ (nextSt crypto addr codec st (.global .tick)).sched.donet :=
            hd.1.2 hm
        rw [ht', hd.2 hm]
        have hD := hDle hm
        simp only [p9McSuspF, hm, hm', not_true_eq_false, ↓reduceIte]
        generalize st.sched.donet.get! id = D at hD hno hnfTO ⊢
        split_ifs <;> first
          | (left; left; dsimp only; mcomega)
          | (left; right; dsimp only; constructor <;> mcomega)
          | (right; refine ⟨hnfTO hno (fun _ => ?_), rfl, rfl⟩; mcomega)
      · have ht' : (nextSt crypto addr codec st (.global g)).sched.time =
            st.sched.time := by
          rw [htime, ite_eq_right
              (fun h => htk ⟨EnumeratedNetwork.Transition.global.inj h.1, h.2⟩)]
        have hnT : ¬ SimpleNetwork.Fair .tickF st
            (.global g : Transition Nonce) :=
          fun h => htk (by
            obtain ⟨h1, h2⟩ := (CoreTimer.fair_tick st _).1 h
            exact ⟨EnumeratedNetwork.Transition.global.inj h1, h2⟩)
        exact hSame ht' hd.1 hd.2 hnT hno
    · have ht' : (nextSt crypto addr codec st (.local_ d ctx l)).sched.time =
          st.sched.time := by rw [htime, ite_eq_right (fun h => by cases h.1)]
      have hnT : ¬ SimpleNetwork.Fair .tickF st
          (.local_ d ctx l : Transition Nonce) :=
        fun h => by cases ((CoreTimer.fair_tick st _).1 h).1
      by_cases hto : ∃ ltime, l = .timeout ltime ∧ d = id ∧
          ltime ≤ st.sched.time
      · obtain ⟨ltime, rfl, rfl, hle⟩ := hto
        have hdT := hdonT hle
        by_cases hins : d ∉ st.sched.donet ∨ ltime > st.sched.donet.get! d
        · have hlt := hfire ctx ltime rfl hle
              (fun hm => hins.resolve_left (not_not.mpr hm))
          rw [ite_eq_left hins] at hdT
          have hm' : d ∈ (nextSt crypto addr codec st
              (.local_ d ctx (.timeout ltime))).sched.donet := by rw [hdT]; simp
          rw [ht', hdT, Dafny.Map.get!_insert_self]
          simp only [p9McSuspF, Dafny.Map.mem_insert, true_or,
              not_true_eq_false, ↓reduceIte]
          by_cases hm : d ∈ st.sched.donet
          · have hgt := hins.resolve_left (not_not.mpr hm)
            have hD := hDle hm
            simp only [hm, not_true_eq_false, ↓reduceIte]
            generalize st.sched.donet.get! d = D at hD hgt ⊢
            split_ifs <;> first
              | (right; exact ⟨hnT, rfl, rfl⟩)
              | (left; left; dsimp only; mcomega)
              | (left; right; dsimp only; constructor <;> mcomega)
          · simp only [hm, not_false_eq_true, ↓reduceIte]
            split_ifs <;> first
              | (right; exact ⟨hnT, rfl, rfl⟩)
              | (left; left; dsimp only; mcomega)
              | (left; right; dsimp only; constructor <;> mcomega)
        · rw [ite_eq_right hins] at hdT
          refine hSame ht' (by rw [hdT]) (fun _ => by rw [hdT]) hnT ?_
          intro ctx' lt htr hle' hgt
          injection htr with _ _ hl
          injection hl with hl
          subst hl
          apply hins
          by_cases hm : d ∈ st.sched.donet
          · exact Or.inr (hgt hm)
          · exact Or.inl hm
      · have hd := hdon id (by
          cases l with
          | timeout ltime =>
            rintro ⟨rfl, hle⟩
            exact hto ⟨ltime, rfl, rfl, hle⟩
          | _ => simp)
        refine hSame ht' hd.1 hd.2 hnT ?_
        intro ctx' lt htr hle' _
        injection htr with hd1 _ hl
        exact hto ⟨lt, hl, hd1, hle'⟩
  · rw [p9_mc_suspectMeasure_f st id key epoch hSA]
    have hz : suspectMeasure (nextSt crypto addr codec st tr) id key epoch =
        ((0, 0), .stabilizeF) := by
      simp only [suspectMeasure, hSA', not_false_eq_true, ↓reduceIte]
    rw [hz]
    left; exact p9McSuspF_pos _ _ _ _ _

theorem task_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (task : AbstractCoreReq.Task) (st : State)
    (tr : Transition Nonce) (h : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.NatNat interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measure_ (Invar crypto addr)
        CoreReqImplementation.program
      (AbstractCoreReq.Fair (privateCall crypto codec) crypto codec)
      (fun _ _ => True) task st tr := by
  have key : Invar crypto addr codec cparams st →
      ¬ AbstractCoreReq.FairHelper (privateCall crypto codec)
        crypto codec task
        (aState codec cparams st) (aTrans crypto addr codec cparams st tr) →
      Orders.NatNat
        (measure_ crypto codec cparams task (nextSt crypto addr codec st tr)).1
        (measure_ crypto codec cparams task st).1 ∨
      (¬ SimpleNetwork.Fair (measure_ crypto codec cparams task st).2 st tr ∧
        (measure_ crypto codec cparams task st).1 =
          (measure_ crypto codec cparams task (nextSt crypto addr codec st tr)).1 ∧
        (measure_ crypto codec cparams task st).2 =
          (measure_ crypto codec cparams task
              (nextSt crypto addr codec st tr)).2) := by
    intro hinv hf
    cases task with
    | gossipF src dest epoch =>
      have hen : AbstractCoreReq.GossipEnabled (aState codec cparams st)
          (aTrans crypto addr codec cparams st tr) src dest epoch := by
        by_contra hc; apply hf; intro h'; exact absurd h' hc
      have :=
          gossip_task crypto (addr := addr) codec cparams st tr src dest epoch h hinv hen hf
      simpa only [measure_] using this
    | suspectF id key epoch =>
      have hen : AbstractCoreReq.SuspectEnabled (aState codec cparams st)
          (aTrans crypto addr codec cparams st tr) id key epoch := by
        by_contra hc; apply hf; intro h'; exact absurd h' hc
      have hnd : ¬ SuspectDone (aState codec cparams st)
          (aTrans crypto addr codec cparams st tr) id := by
        intro hd; apply hf; intro _
        obtain ⟨-, -, hm⟩ := hd
        revert hm
        generalize (aTrans crypto addr codec cparams st tr).base = b
        rcases b with g | ⟨d, ctx, _ | lt | _⟩ <;> simp
      have :=
          suspect_task_k crypto (addr := addr) codec cparams st tr id key epoch hinv hen hnd
      simpa only [measure_] using this
  simp only [ProofBuilder.ReducedConditionsTaskAt]
  intro ⟨hinv, _⟩
  by_cases hf : AbstractCoreReq.FairHelper (privateCall crypto codec)
      crypto codec task
      (aState codec cparams st) (aTrans crypto addr codec cparams st tr)
  · left; exact hf
  · right; exact key hinv hf

end CoreReqRemoveNetwork
