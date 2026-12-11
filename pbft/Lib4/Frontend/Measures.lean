import Lib4.Frontend.OneStep

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (SeqNum View Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace FrontendRemoveNetwork

theorem requestEnabled_iff {P Nonce : Type} (st : AbstractFrontend.State P)
    (tr : AbstractFrontend.Transition P Nonce)
    (src : NodeID) (cnt : FrontendAPI.Counter) (dest : NodeID) :
    AbstractFrontend.RequestEnabled st tr src cnt dest ↔ (src < st.nodes.length ∧
      st.nodes[src]!.isSome = true ∧ dest < st.nodes.length ∧
      st.nodes[dest]!.isSome = true ∧ cnt < (st.nodes[src]!.get!).submitted ∧
      cnt ≥ (st.nodes[src]!.get!).notified ∧
      cnt ≥ (st.nodes[src]!.get!).low ∧
      st.stable = true ∧ dest ∈ st.extra.params.replicas) := by
  unfold AbstractFrontend.RequestEnabled
  constructor
  · rintro ⟨a, b, ha, hb, h1, h2, h3, h4, h5⟩
    obtain ⟨hl, hs, rfl⟩ := honestNode_iff_get!.1 ha
    obtain ⟨hl', hs', rfl⟩ := honestNode_iff_get!.1 hb
    exact ⟨hl, hs, hl', hs', h1, h2, h3, h4, h5⟩
  · rintro ⟨hl, hs, hl', hs', h1, h2, h3, h4, h5⟩
    exact ⟨_, _, honestNode_iff_get!.2 ⟨hl, hs, rfl⟩,
      honestNode_iff_get!.2 ⟨hl', hs', rfl⟩, h1, h2, h3, h4, h5⟩

theorem reqCreated_in (codec : Codec.Bytes FrontendAPI.Message)
    (pay : Runtime.Message) (src : NodeID) (cnt : FrontendAPI.Counter)
    (dest : NodeID) (pendingm : Finset EnumeratedNetwork.MessageEvent) (x : Nat) :
    x ∈ reqCreated codec pay src cnt dest pendingm ↔
      reqEvent codec pay src cnt dest x ∈ pendingm := by
  simp only [reqCreated, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, heq⟩, rfl⟩
    rw [← heq]; exact he
  · intro h
    exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem min_le (xs : Finset Nat) (y : Nat) (h : y ∈ xs) :
    Set_.min_ xs ∈ xs ∧ Set_.min_ xs ≤ y := by
  have hs := Set_.min_spec xs
  have hc : xs.card ≠ 0 := Finset.card_ne_zero.mpr ⟨y, h⟩
  simp only [hc, ↓reduceIte] at hs
  refine ⟨hs.1, ?_⟩
  have := hs.2
  simp only [Set_.boundedLess, decide_eq_true_eq] at this
  exact this y h

theorem min_eq (xs : Finset Nat) (m : Nat) (h1 : m ∈ xs)
    (h2 : ∀ y, y ∈ xs → m ≤ y) : Set_.min_ xs = m := by
  have := min_le xs m h1
  exact Nat.le_antisymm this.2 (h2 _ this.1)

macro "mcomega" : tactic =>
  `(tactic| first | omega | ((try unfold Time at *) <;> (try unfold NodeID at *) <;>
    (try unfold FrontendImplementation.Counter at *) <;>
    (try unfold FrontendAPI.Counter at *) <;> (try unfold Counter at *) <;>
    (try unfold SeqNum at *) <;> (try unfold View at *) <;>
    omega))

theorem mc_timerMeasure_eq (st S : FrontendNetwork.State)
    (src : NodeID) (n n' : FrontendImplementation.Node) (base : Nat)
    (ht : S.sched.time = st.sched.time)
    (hm : src ∈ S.sched.donet ↔ src ∈ st.sched.donet)
    (hg : src ∈ st.sched.donet → S.sched.donet.get! src =
        st.sched.donet.get! src)
    (hp : n'.params = n.params) (hs : n'.sent = n.sent) :
    timerMeasure S src n' base = timerMeasure st src n base := by
  unfold timerMeasure stepTime
  rw [ht, hp, hs]
  by_cases h : src ∈ st.sched.donet
  · simp only [hm, h, hg h, true_and, ite_true]
  · simp only [hm, h, false_and, ite_false]

theorem mc_fair_tick {Nonce : Type} (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce) :
    SimpleNetwork.Fair .tickF st tr ↔
      (tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length) := by
  rcases tr with g | ⟨_, _, _⟩
  · cases g <;> simp [SimpleNetwork.Fair]
  · simp [SimpleNetwork.Fair]

theorem mc_timerMeasure_a (st : FrontendNetwork.State) (src : NodeID)
    (n : FrontendImplementation.Node) (base : Nat)
    (h : st.sched.time < n.params.duration + n.sent + 1) :
    timerMeasure st src n base =
      ((base + 2, n.params.duration + n.sent + 1 - st.sched.time), .tickF) := by
  simp only [timerMeasure, h, ite_true]

theorem mc_timerMeasure_b (st : FrontendNetwork.State) (src : NodeID)
    (n : FrontendImplementation.Node) (base : Nat)
    (h : ¬ st.sched.time < n.params.duration + n.sent + 1)
    (hb : src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time) :
    timerMeasure st src n base = ((base + 1, 2), .tickF) := by
  simp only [timerMeasure, h, ite_false]
  rw [ite_eq_left_iff.mpr (fun h' => absurd hb h')]

theorem mc_timerMeasure_c (st : FrontendNetwork.State) (src : NodeID)
    (n : FrontendImplementation.Node) (base : Nat)
    (h : ¬ st.sched.time < n.params.duration + n.sent + 1)
    (hb : ¬ (src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time)) :
    timerMeasure st src n base = ((base + 1,
          (if stepTime st src < (if src ∈ st.sched.donet then 0 else 1) +
          (n.params.duration + n.sent) then
        (if src ∈ st.sched.donet then 0 else 1) + (n.params.duration + n.sent) -
            stepTime st src
        else 0) + 1), .timeoutF src) := by
  simp only [timerMeasure, h, ite_false]
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' hb)]

theorem timer_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (src : NodeID) (base : Nat) (h1 : Invar crypto addr codec cparams st)
    (h2 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true)
    (h3 : let st' := nextSt crypto addr codec st tr
      let n := st.nodes[src]!.get!
      src < st'.nodes.length ∧ st'.nodes[src]!.isSome = true ∧
      (let n' := st'.nodes[src]!.get!
       n'.params = n.params ∧
       n'.sent = n.sent ∧
       (match tr with
        | .local_ dest _ (.timeout ltime) =>
          dest = src ∧ ltime ≤ st.sched.time ∧
            (src ∈ st.sched.donet → ltime > st.sched.donet.get! src) →
            ltime ≤ n.params.duration + n.sent
        | _ => True))) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := timerMeasure st src st.nodes[src]!.get! base
    let (amu', ctask') := timerMeasure st' src st'.nodes[src]!.get! base
    Orders.NatNat amu' amu ∨
        (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  intro st'
  obtain ⟨_, _, hp, hsent, hto⟩ := h3
  obtain ⟨_, htime', _, _, hdon, hdonT⟩ := net_stepK crypto (addr := addr) codec st tr
    h1.2.2.2.1
  have hdle : src ∈ st.sched.donet → st.sched.donet.get! src ≤ st.sched.time :=
      h1.2.1.1 src
  have key : Orders.NatNat
      (timerMeasure (nextSt crypto addr codec st tr) src
        (nextSt crypto addr codec st tr).nodes[src]!.get! base).1
      (timerMeasure st src st.nodes[src]!.get! base).1 ∨
      (¬ SimpleNetwork.Fair (timerMeasure st src st.nodes[src]!.get! base).2 st
        tr ∧ (timerMeasure st src st.nodes[src]!.get! base).1 =
          (timerMeasure (nextSt crypto addr codec st tr) src
            (nextSt crypto addr codec st tr).nodes[src]!.get! base).1 ∧
        (timerMeasure st src st.nodes[src]!.get! base).2 =
          (timerMeasure (nextSt crypto addr codec st tr) src
            (nextSt crypto addr codec st tr).nodes[src]!.get! base).2) := by
    have hsrcl := h2.1
    clear h2 h1
    generalize st.nodes[src]!.get! = n at *
    generalize (nextSt crypto addr codec st tr).nodes[src]!.get! = n' at *
    generalize nextSt crypto addr codec st tr = S at *
    have hsend : n'.params.duration + n'.sent = n.params.duration +
        n.sent := by rw [hp, hsent]
    have hpre :
        ¬ (src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time) →
        src < st.nodes.length ∧
          (src ∈ st.sched.donet → st.sched.time > st.sched.donet.get! src) :=
      fun hB =>
        ⟨hsrcl, fun hm => by have := hdle hm; by_contra hc; exact hB
                              ⟨hm, by mcomega⟩⟩
    by_cases htick : tr = .global .tick ∧
        EnumeratedNetwork.TickOk st.sched st.nodes.length
    · obtain ⟨rfl, htok⟩ := htick
      have ht' : S.sched.time = st.sched.time + 1 := by rw [htime']; simp [htok]
      obtain ⟨hd1, hd2⟩ := hdon src (by simp)
      by_cases hA : st.sched.time < n.params.duration + n.sent + 1
      · rw [mc_timerMeasure_a st src n base hA]
        by_cases hA' : S.sched.time < n'.params.duration + n'.sent + 1
        · rw [mc_timerMeasure_a S src n' base hA']
          left; right; refine ⟨rfl, ?_⟩
          show n'.params.duration + n'.sent + 1 - S.sched.time <
            n.params.duration + n.sent + 1 - st.sched.time
          mcomega
        · left; left
          by_cases hB' : src ∈ S.sched.donet ∧
              S.sched.donet.get! src ≥ S.sched.time
          · rw [mc_timerMeasure_b S src n' base hA' hB'];
                show base + 1 < base + 2; omega
          · rw [mc_timerMeasure_c S src n' base hA' hB'];
                show base + 1 < base + 2; omega
      · have hA' : ¬ S.sched.time < n'.params.duration + n'.sent +
            1 := by mcomega
        by_cases hB : src ∈ st.sched.donet ∧
            st.sched.donet.get! src ≥ st.sched.time
        · have hB' :
              ¬ (src ∈ S.sched.donet ∧ S.sched.donet.get! src ≥ S.sched.time) :=
              by
            rintro ⟨_, h⟩; rw [hd2 hB.1] at h; have := hdle hB.1; mcomega
          have hdT : st.sched.donet.get! src =
              st.sched.time := by have := hdle hB.1; mcomega
          rw [mc_timerMeasure_b st src n base hA hB, mc_timerMeasure_c S src
              n' base hA' hB']
          left; right; refine ⟨rfl, ?_⟩
          simp only [stepTime, hd1, hB.1, ite_true, hd2 hB.1, hdT]
          split_ifs <;> mcomega
        · have hB' :
              ¬ (src ∈ S.sched.donet ∧ S.sched.donet.get! src ≥ S.sched.time) :=
              by
            rintro ⟨h1, h⟩; rw [hd1] at h1; rw [hd2 h1] at h; have :=
                                                               hdle h1; mcomega
          rw [mc_timerMeasure_c st src n base hA hB, mc_timerMeasure_c S src
              n' base hA' hB']
          right
          refine ⟨?_, ?_, rfl⟩
          · simp only [SimpleNetwork.Fair]
            intro h
            exact h (hpre hB)
          · simp only [stepTime, hsend, hd1]
            by_cases hm : src ∈ st.sched.donet
            · simp only [hm, ite_true, hd2 hm]
            · simp only [hm, ite_false]
    · have ht' : S.sched.time = st.sched.time := by
        rw [htime', ite_eq_right_iff.mpr (fun h => absurd h htick)]
      have hnf : ¬ SimpleNetwork.Fair .tickF st tr :=
          fun h => htick ((mc_fair_tick st tr).mp h)
      by_cases hto' : ∃ ctx ltime, tr = .local_ src ctx (.timeout ltime) ∧
          ltime ≤ st.sched.time
      · obtain ⟨ctx, ltime, rfl, hle⟩ := hto'
        have hdT := hdonT hle
        by_cases hA : st.sched.time < n.params.duration + n.sent + 1
        · have hA' : S.sched.time < n'.params.duration + n'.sent + 1 := by
            rw [ht', hsend]; exact hA
          rw [mc_timerMeasure_a st src n base hA,
              mc_timerMeasure_a S src n' base hA']
          right; refine ⟨hnf, ?_, rfl⟩
          rw [ht', hsend]
        · have hA' : ¬ S.sched.time < n'.params.duration + n'.sent + 1 := by
            rw [ht', hsend]; exact hA
          by_cases hB : src ∈ st.sched.donet ∧
              st.sched.donet.get! src ≥ st.sched.time
          · have hnoins :
                ¬ (src ∉ st.sched.donet ∨ ltime > st.sched.donet.get! src) := by
              rintro (h | h)
              · exact h hB.1
              · have := hB.2; mcomega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnoins)] at hdT
            rw [mc_timerMeasure_eq st S src n n' base ht' (by rw [hdT])
              (fun _ => by rw [hdT]) hp
              hsent, mc_timerMeasure_b st src n base hA hB]
            right; exact ⟨hnf, rfl, rfl⟩
          · rw [mc_timerMeasure_c st src n base hA hB]
            by_cases hins : src ∉ st.sched.donet ∨
                ltime > st.sched.donet.get! src
            · rw [ite_eq_left_iff.mpr (fun h => absurd hins h)] at hdT
              have hle2 : ltime ≤ n.params.duration + n.sent := by
                apply hto
                refine ⟨rfl, hle, fun hm => ?_⟩
                rcases hins with h | h
                · exact absurd hm h
                · exact h
              have hB' : ¬ (src ∈ S.sched.donet ∧ S.sched.donet.get! src ≥
                  S.sched.time) := by
                rintro ⟨_, h⟩
                rw [hdT, Dafny.Map.get!_insert_self, ht'] at h
                mcomega
              rw [mc_timerMeasure_c S src n' base hA' hB']
              left; right; refine ⟨rfl, ?_⟩
              simp only [stepTime, ite_true, hsend, hdT,
                Dafny.Map.get!_insert_self, Dafny.Map.mem_insert, true_or]
              by_cases hm : src ∈ st.sched.donet
              · have hgt : ltime > st.sched.donet.get! src := by
                  rcases hins with h | h
                  · exact absurd hm h
                  · exact h
                simp only [hm, ite_true]
                split_ifs <;> mcomega
              · simp only [hm, ite_false]
                split_ifs <;> mcomega
            · have hnoins := hins
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnoins)] at hdT
              rw [mc_timerMeasure_eq st S src n n' base ht' (by rw [hdT])
                (fun _ => by rw [hdT]) hp
                hsent, mc_timerMeasure_c st src n base hA hB]
              right; refine ⟨?_, rfl, rfl⟩
              simp only [SimpleNetwork.Fair]
              intro h
              have hm : src ∈ st.sched.donet := by
                by_contra hm; exact hins (Or.inl hm)
              have hgt := (h (hpre hB)).2.2 hm
              exact hins (Or.inr hgt)
      · have hnd := hdon src (by
          rcases tr with g | ⟨dest, ctx, l⟩
          · simp
          · cases l with
            | timeout ltime =>
              simp only
              rintro ⟨rfl, h⟩
              exact hto' ⟨ctx, ltime, rfl, h⟩
            | _ => simp)
        rw [mc_timerMeasure_eq st S src n n' base ht' hnd.1 hnd.2 hp hsent]
        right; refine ⟨?_, rfl, rfl⟩
        by_cases hA : st.sched.time < n.params.duration + n.sent + 1
        · rw [mc_timerMeasure_a st src n base hA]; exact hnf
        · by_cases hB : src ∈ st.sched.donet ∧
              st.sched.donet.get! src ≥ st.sched.time
          · rw [mc_timerMeasure_b st src n base hA hB]; exact hnf
          · rw [mc_timerMeasure_c st src n base hA hB]
            simp only [SimpleNetwork.Fair]
            intro h
            have h' := h (hpre hB)
            rcases tr with g | ⟨dest, ctx, l⟩
            · exact h'
            · cases l with
              | timeout ltime =>
                obtain ⟨hd, hlt, _⟩ := h'
                subst hd
                exact hto' ⟨ctx, ltime, rfl, hlt⟩
              | _ => exact h'
  revert key
  rcases timerMeasure st src st.nodes[src]!.get! base with ⟨amu, ctask⟩
  rcases timerMeasure (nextSt crypto addr codec st tr) src
    (nextSt crypto addr codec st tr).nodes[src]!.get! base with ⟨amu', ctask'⟩
  exact id

theorem validate_req {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message) (priv : Private)
    (id src : NodeID) (cnt : FrontendAPI.Counter)
    (pay : Runtime.Message) (sig : Signature)
    (hinv : Codec.Invertible codec) (hs : src < priv.nodes.length)
    (hv : verifier crypto priv src (reqRawP codec cnt pay) sig () = true) :
    validateRequest crypto codec priv id (reqMsgP codec src cnt pay) [sig] =
      some ((src, cnt), ClientValueCodec.encode
        { src := src, cnt := cnt, pay := pay },
        RuntimeLibrary.packPair (reqMsgP codec src cnt pay) sig) := by
  have h1 := decodes codec (.request src (reqRawP codec cnt pay)) hinv
  have h2 := decodes codec (.rawRequest cnt pay) hinv
  simp only [reqMsgP, reqRawP] at h1 h2 hv ⊢
  simp [validateRequest, h1, h2, hv, Nat.not_le.mpr hs]

theorem issued_get (codec : Codec.Bytes FrontendAPI.Message)
    (n : FrontendImplementation.Node) (cnt : Nat) (h : cnt < n.nextCounter) :
    (interpretNodeHelper n).issued[cnt]! = issuedAt n.issued cnt ∧
    cnt < (interpretNodeHelper n).issued.length := by
  simp only [interpretNodeHelper, interpretIssued,
    interpretIssuedOf, Dafny.Seq.gen, List.length_ofFn]
  refine ⟨?_, h⟩
  rw [getElem!_pos _ _ (by simp [h])]
  simp

theorem deliver_fair {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (src : NodeID) (cnt : FrontendAPI.Counter)
    (dest : NodeID) (created0 : Nat) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) (h3 : Active st src cnt dest)
    (h4 : reqEvent codec (issuedAt st.nodes[src]!.get!.issued cnt) src cnt
      dest created0 ∈ st.sched.pendingm) (h5 : SimpleNetwork.Fair (.messageF
          (reqEvent codec (issuedAt st.nodes[src]!.get!.issued cnt) src cnt
          dest created0)) st tr) :
    AbstractFrontend.FairHelper (privateCall crypto codec) crypto
      (.requestF src cnt dest)
      (aState codec cparams st) (aTrans crypto addr codec cparams st tr) := by
  have hf := h5 h4
  have hpend := h4
  rcases tr with g | ⟨d, ctx, l⟩
  · exact hf.elim
  cases l with
  | timeout _ => exact hf.elim
  | interrupt => exact hf.elim
  | message created src' msg presigs =>
  obtain ⟨hd, hc, hs, hm, hp⟩ := hf
  simp only [reqEvent] at hd hc hs hm hp
  subst d created src' msg
  have hlen :
      presigs.length = 1 := by rw [← EnumeratedNetwork.presigsMessages_spec, hp]; rfl
  obtain ⟨⟨raw', nonce⟩, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hraw :
      raw' = reqRawP codec cnt (issuedAt st.nodes[src]!.get!.issued cnt) := by
    simpa [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen] using hp
  subst hraw
  generalize hpay : issuedAt st.nodes[src]!.get!.issued cnt = pay at *
  have hbase :
      (aTrans crypto addr codec cparams st (.local_ dest ctx (.message created0 src
      (reqMsgP codec src cnt pay) [(reqRawP codec cnt pay, nonce)]))).base =
      .local_ dest ctx (.message created0 src (reqMsgP codec src cnt pay)
        [(reqRawP codec cnt pay, nonce)]) := by
    simp [aTrans, NetworkAbstraction.filterTransition]
  have hevt :
      EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx (.message created0 src
      (reqMsgP codec src cnt pay) [(reqRawP codec cnt pay, nonce)]) :
        FrontendNetwork.Transition Nonce) =
      .message (reqMsgP codec src cnt pay)
        [crypto.sig (src, reqRawP codec cnt pay, nonce)] := by
    simp [EnumeratedNetwork.transitionEvent, EnumeratedNetwork.signMessages, Dafny.Seq.gen]
  have hsigned :
      EnumeratedNetwork.Envelope.mk src (reqRawP codec cnt pay) ∈ st.sched.signed := by
    have := h2.2.1.2.2 _ 0 ⟨h4, by simp [reqEvent]⟩
    simpa [reqEvent] using this
  have hv : verifier crypto (Private.mk st.nodes st.sched.signed) src
      (reqRawP codec cnt pay)
      (crypto.sig (src, reqRawP codec cnt pay, nonce)) () = true := by
    simp only [verifier, EnumeratedNetwork.nodeVerify_eq_true_iff, honestNodes_length]
    refine ⟨h3.2.1, ?_⟩
    simp [EnumeratedNetwork.verify, EnumeratedNetwork.ValidSig, hsigned]; exact ⟨nonce, rfl⟩
  have hval :=
    validate_req crypto codec (Private.mk st.nodes st.sched.signed)
    dest src cnt pay (crypto.sig (src, reqRawP codec cnt pay, nonce)) h1 h3.2.1
      hv
  unfold AbstractFrontend.FairHelper
  simp only [hbase, hevt]
  intro hen
  have hpriv : (aState codec cparams st).extra.priv =
      Private.mk st.nodes st.sched.signed := rfl
  have hreq :
      (privateCall crypto codec).request (Private.mk st.nodes st.sched.signed)
      dest
      (reqMsgP codec src cnt pay)
          [crypto.sig (src, reqRawP codec cnt pay, nonce)] =
      some ((src, cnt), ClientValueCodec.encode
        { src := src, cnt := cnt, pay := pay },
        RuntimeLibrary.packPair (reqMsgP codec src cnt pay)
          (crypto.sig (src, reqRawP codec cnt pay, nonce))) := hval
  rw [requestEnabled_iff] at hen
  obtain ⟨-, -, -, -, -, -, -, -⟩ := hen
  have hns := (a_nodeAt codec cparams st src).2.2 ⟨h3.2.1, h3.2.2.1⟩
  have hinv := h2.1 src ⟨h3.2.1, h3.2.2.1⟩
  have hiss := issued_get codec st.nodes[src]!.get! cnt (by
    have ha : st.nodes[src]!.get!.submitted ≤ st.nodes[src]!.get!.nextCounter :=
      hinv.2.2.2.2.2.1
    have hb : cnt < st.nodes[src]!.get!.submitted := h3.2.2.2.2.2.1
    exact Nat.lt_of_lt_of_le hb ha)
  refine ⟨trivial, RuntimeLibrary.packPair (reqMsgP codec src cnt pay)
    (crypto.sig (src, reqRawP codec cnt pay, nonce)), ?_⟩
  rw [hpriv, hns, hiss.1, hpay]
  exact hreq

def RequestCtx {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (src : NodeID) (cnt : FrontendAPI.Counter) (dest : NodeID) : Prop :=
  Codec.Invertible codec ∧
  Invar crypto addr codec cparams st ∧
  AbstractFrontend.RequestEnabled (aState codec cparams st)
    (aTrans crypto addr codec cparams st tr) src cnt dest ∧
  ¬ AbstractFrontend.FairHelper (privateCall crypto codec) crypto
    (.requestF src cnt dest) (aState codec cparams st)
      (aTrans crypto addr codec cparams st tr)

theorem requestCtx_facts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (src : NodeID) (cnt : FrontendAPI.Counter) (dest : NodeID)
    (h : RequestCtx crypto addr codec cparams st tr src cnt dest) :
    Active st src cnt dest ∧
    (match tr with
     | .local_ d _ _ => d = src → cnt ≥ st.nodes[src]!.get!.notified
     | .global _ => True) ∧
    (let st' := nextSt crypto addr codec st tr
     Active st' src cnt dest ∧
     cnt ∈ st.nodes[src]!.get!.issued ∧
     issuedAt st'.nodes[src]!.get!.issued cnt =
       issuedAt st.nodes[src]!.get!.issued cnt ∧
     budget st'.nodes[src]!.get! cnt ≤ budget st.nodes[src]!.get! cnt) := by
  obtain ⟨hcod, hinvh, hen, _⟩ := h
  rw [requestEnabled_iff] at hen
  obtain ⟨hsl, hss, hdl, hds, hsub, hexp, _, hstab, hrepA⟩ := hen
  obtain ⟨hlenA, hsomeA, hnodeA⟩ := a_nodeAt codec cparams st src
  obtain ⟨_, hsomeD, _⟩ := a_nodeAt codec cparams st dest
  rw [hlenA] at hsl hdl
  rw [hsomeA hsl] at hss
  rw [hsomeD hdl] at hds
  rw [hnodeA ⟨hsl, hss⟩] at hsub
  have hstab' : st.sched.stable = true := hstab
  have hrep : dest ∈ st.nodes[src]!.get!.params.replicas := by
    have e : st.nodes[src]!.get!.params.replicas =
        (aState codec cparams st).extra.params.replicas :=
      (hinvh.1 src ⟨hsl, hss⟩).2.2.2.2.2.2.2.2.2
    rw [e]; exact hrepA
  have hact : Active st src cnt dest := ⟨hstab', hsl, hss, hdl, hds, hsub, hrep⟩
  refine ⟨hact, ?_, ?_⟩
  · rcases tr with g | ⟨d, ctx, l⟩
    · trivial
    · intro _
      rw [hnodeA ⟨hsl, hss⟩] at hexp
      exact hexp
  · intro st'
    simp only [st']
    obtain ⟨hstab2, _⟩ := net_stepK crypto (addr := addr) codec st tr hinvh.2.2.2.1
    obtain ⟨_, hlen', hsome', _⟩ := invar_next crypto (addr := addr) codec cparams st tr hinvh
    obtain ⟨hl', hs', hp, hsub', hiss, _⟩ :=
        src_step crypto (addr := addr) codec cparams st tr src hinvh ⟨hsl, hss⟩
    have hinv := hinvh.1 src ⟨hsl, hss⟩
    have hsn :
        st.nodes[src]!.get!.submitted ≤ st.nodes[src]!.get!.nextCounter :=
      hinv.2.2.2.2.2.1
    have hcin : cnt ∈ st.nodes[src]!.get!.issued :=
      (hinv.2.2.2.2.1 cnt).mpr (Nat.lt_of_lt_of_le hsub hsn)
    refine ⟨⟨hstab2 hstab', hl', hs', ?_, ?_, ?_⟩, hcin, ?_, ?_⟩
    · show dest < (nextSt crypto addr codec st tr).nodes.length
      rw [hlen']; exact hdl
    · show (nextSt crypto addr codec st tr).nodes[dest]!.isSome = true
      rw [hsome' dest hdl]; exact hds
    · exact ⟨Nat.lt_of_lt_of_le hsub hsub', by rw [hp]; exact hrep⟩
    · obtain ⟨hc', hg'⟩ := hiss cnt hcin
      simp only [issuedAt, hc', hcin, ↓reduceIte, hg']
    · simp only [budget, hp]
      split_ifs <;> mcomega

theorem requestCtx_low {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (src : NodeID) (cnt : FrontendAPI.Counter) (dest : NodeID)
    (h : RequestCtx crypto addr codec cparams st tr src cnt dest) :
    st.nodes[src]!.get!.low ≤ cnt := by
  obtain ⟨_, _, hen, _⟩ := h
  rw [requestEnabled_iff] at hen
  obtain ⟨hsl, hss, _, _, _, _, hlow, _⟩ := hen
  obtain ⟨hlenA, hsomeA, hnodeA⟩ := a_nodeAt codec cparams st src
  rw [hlenA] at hsl
  rw [hsomeA hsl] at hss
  rw [hnodeA ⟨hsl, hss⟩] at hlow
  exact hlow

theorem mc_requestMeasure_pend
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (src : NodeID)
    (cnt : FrontendAPI.Counter)
    (dest : NodeID) (h1 : Active st src cnt dest)
    (hn : st.nodes[src]!.get!.notified ≤ cnt) (h2 :
      (reqCreated codec (issuedAt st.nodes[src]!.get!.issued cnt) src cnt dest
      st.sched.pendingm).card > 0) : requestMeasure codec st src cnt dest =
      ((3 * budget st.nodes[src]!.get! cnt + 1, 0), .messageF (reqEvent codec
        (issuedAt st.nodes[src]!.get!.issued cnt) src cnt dest (Set_.min_
          (reqCreated codec (issuedAt st.nodes[src]!.get!.issued cnt) src cnt
          dest st.sched.pendingm)))) := by
  simp only [requestMeasure, h1, hn, and_self, not_true_eq_false, ↓reduceIte,
    h2]

theorem mc_requestMeasure_wait
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (src : NodeID)
    (cnt : FrontendAPI.Counter)
    (dest : NodeID) (h1 : Active st src cnt dest)
    (hn : st.nodes[src]!.get!.notified ≤ cnt) (h2 :
      ¬ (reqCreated codec (issuedAt st.nodes[src]!.get!.issued cnt) src cnt dest
      st.sched.pendingm).card > 0) : requestMeasure codec st src cnt dest =
      timerMeasure st src st.nodes[src]!.get!
        (3 * budget st.nodes[src]!.get! cnt + 1) := by
  simp only [requestMeasure, h1, hn, and_self, not_true_eq_false, ↓reduceIte,
    h2]

theorem mc_fair_removed {Nonce : Type} (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce) (e : EnumeratedNetwork.MessageEvent)
    (h : (match tr with | .local_ _ _ (.message ..) => True | _ => False) ∧
        e = removed tr) :
    SimpleNetwork.Fair (.messageF e) st tr := by
  obtain ⟨hm, rfl⟩ := h
  rcases tr with g | ⟨d, ctx, l⟩
  · exact hm.elim
  · cases l with
    | message created src msg presigs =>
      intro _
      simp [removed]
    | _ => exact hm.elim

theorem request_phase0 {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (src : NodeID) (cnt : FrontendAPI.Counter) (dest : NodeID)
    (h1 : RequestCtx crypto addr codec cparams st tr src cnt dest)
    (h2 : Active st src cnt dest)
    (h2n : st.nodes[src]!.get!.notified ≤ cnt)
    (h3 : let st' := nextSt crypto addr codec st tr
      Active st' src cnt dest ∧
      budget st'.nodes[src]!.get! cnt = budget st.nodes[src]!.get! cnt ∧
      issuedAt st'.nodes[src]!.get!.issued cnt =
        issuedAt st.nodes[src]!.get!.issued cnt)
    (h3n : (nextSt crypto addr codec st tr).nodes[src]!.get!.notified ≤ cnt)
    (h4 :
      (reqCreated codec (issuedAt st.nodes[src]!.get!.issued cnt) src cnt dest
      st.sched.pendingm).card > 0) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := requestMeasure codec st src cnt dest
    let (amu', ctask') := requestMeasure codec st' src cnt dest
    Orders.NatNat amu' amu ∨
      (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  obtain ⟨hA', hB', hI'⟩ := h3
  obtain ⟨hcod, hinvh, _, hnf⟩ := h1
  obtain ⟨_, _, hkeep, hnew, _⟩ := net_stepK crypto (addr := addr) codec st tr hinvh.2.2.2.1
  have hcr : ∀ e, e ∈ st.sched.pendingm → e.created ≤ st.sched.time :=
      hinvh.2.1.2.1
  generalize hpay : issuedAt st.nodes[src]!.get!.issued cnt = pay at *
  set created := reqCreated codec pay src cnt dest st.sched.pendingm with hcd
  have hfm := Set_.min_mem created h4
  have he :
      reqEvent codec pay src cnt dest (Set_.min_ created) ∈ st.sched.pendingm :=
    (reqCreated_in _ _ _ _ _ _ _).mp hfm
  have hnfair : ¬ SimpleNetwork.Fair (.messageF (reqEvent codec pay src cnt dest
      (Set_.min_ created))) st tr := by
    intro hf
    apply hnf
    have := deliver_fair crypto (addr := addr) codec cparams st tr src cnt dest
      (Set_.min_ created) hcod hinvh h2
      (by rw [hpay]; exact he) (by rw [hpay]; exact hf)
    exact this
  have he' : reqEvent codec pay src cnt dest (Set_.min_ created) ∈
      (nextSt crypto addr codec st tr).sched.pendingm :=
    hkeep _ ⟨he, fun hr => hnfair (mc_fair_removed st tr _ hr)⟩
  have hin' : Set_.min_ created ∈ reqCreated codec pay src cnt dest
        (nextSt crypto addr codec st tr).sched.pendingm :=
    (reqCreated_in _ _ _ _ _ _ _).mpr he'
  have hmin : Set_.min_ (reqCreated codec pay src cnt dest
      (nextSt crypto addr codec st tr).sched.pendingm) = Set_.min_ created := by
    apply min_eq _ _ hin'
    intro y hy
    have hy' := (reqCreated_in _ _ _ _ _ _ _).mp hy
    by_cases hold : reqEvent codec pay src cnt dest y ∈ st.sched.pendingm
    · exact (min_le created y ((reqCreated_in _ _ _ _ _ _ _).mpr hold)).2
    · have h5 := hnew _ ⟨hy', hold⟩
      have h6 := hcr _ he
      simp only [reqEvent] at h5 h6
      omega
  have hcard' : (reqCreated codec
      (issuedAt (nextSt crypto addr codec st tr).nodes[src]!.get!.issued
      cnt) src cnt dest (nextSt crypto addr codec st tr).sched.pendingm).card >
        0 := by
    rw [hI']; exact Finset.card_pos.mpr ⟨_, hin'⟩
  intro st'
  simp only [st']
  rw [mc_requestMeasure_pend codec st src cnt dest h2 h2n
      (by rw [hpay]; exact h4),
    mc_requestMeasure_pend codec _ src cnt dest hA' h3n hcard', hI',
      hB', hpay, hmin]
  right
  exact ⟨hnfair, rfl, rfl⟩

theorem mc_timerMeasure_fst (st : FrontendNetwork.State)
    (src : NodeID) (n : FrontendImplementation.Node) (base : Nat) :
    base + 1 ≤ (timerMeasure st src n base).1.1 := by
  by_cases hA : st.sched.time < n.params.duration + n.sent + 1
  · rw [mc_timerMeasure_a st src n base hA]; simp
  · by_cases hB : src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time
    · rw [mc_timerMeasure_b st src n base hA hB]
    · rw [mc_timerMeasure_c st src n base hA hB]

theorem request_wait {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (src : NodeID) (cnt : FrontendAPI.Counter) (dest : NodeID)
    (h1 : RequestCtx crypto addr codec cparams st tr src cnt dest)
    (h2 : Active st src cnt dest)
    (h3 : match tr with
      | .local_ d _ _ => d = src → cnt ≥ st.nodes[src]!.get!.notified
      | .global _ => True)
    (h4 : cnt ∈ st.nodes[src]!.get!.issued)
    (h4n : st.nodes[src]!.get!.notified ≤ cnt)
    (h5 : let st' := nextSt crypto addr codec st tr
      Active st' src cnt dest ∧
      budget st'.nodes[src]!.get! cnt = budget st.nodes[src]!.get! cnt ∧
      issuedAt st'.nodes[src]!.get!.issued cnt =
        issuedAt st.nodes[src]!.get!.issued cnt)
    (h5n : (nextSt crypto addr codec st tr).nodes[src]!.get!.notified ≤ cnt)
    (h6 :
      (reqCreated codec (issuedAt st.nodes[src]!.get!.issued cnt) src cnt dest
      st.sched.pendingm).card = 0) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := requestMeasure codec st src cnt dest
    let (amu', ctask') := requestMeasure codec st' src cnt dest
    Orders.NatNat amu' amu ∨
        (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  obtain ⟨hA', hB', hI'⟩ := h5
  have hlow := requestCtx_low crypto (addr := addr) codec cparams st tr src cnt dest h1
  obtain ⟨hcod, hinvh, _, hnf⟩ := h1
  intro st'
  simp only [st']
  rw [mc_requestMeasure_wait codec st src cnt dest h2 h4n (by omega)]
  by_cases hc' : (reqCreated codec
      (issuedAt (nextSt crypto addr codec st tr).nodes[src]!.get!.issued
      cnt) src cnt dest (nextSt crypto addr codec st tr).sched.pendingm).card > 0
  · rw [mc_requestMeasure_pend codec _ src cnt dest hA' h5n hc', hB']
    have := mc_timerMeasure_fst st src st.nodes[src]!.get!
        (3 * budget st.nodes[src]!.get! cnt + 1)
    revert this
    rcases timerMeasure st src st.nodes[src]!.get!
        (3 * budget st.nodes[src]!.get! cnt + 1) with
      ⟨⟨a1, a2⟩, ctask⟩
    intro this
    left; left
    simp only at this ⊢
    omega
  · rw [mc_requestMeasure_wait codec _ src cnt dest hA' h5n hc', hB']
    have hsl := h2.2.1
    have hss := h2.2.2.1
    obtain ⟨hl', hs', hp, hsub', _, hnok, hloc, htmo⟩ :=
      src_step crypto (addr := addr) codec cparams st tr src hinvh ⟨hsl, hss⟩
    refine timer_step crypto (addr := addr) codec cparams st tr src _ hinvh ⟨hsl, hss⟩
        ⟨hl', hs', hp, ?_⟩
    rcases tr with g | ⟨d, ctx, l⟩
    · rw [hnok (fun h => h.1)]; exact ⟨rfl, trivial⟩
    · by_cases hok : d = src ∧ EnumeratedNetwork.TransitionOk st
          (.local_ d ctx l : FrontendNetwork.Transition Nonce)
      · obtain ⟨rfl, htok⟩ := hok
        have hexp : cnt ≥ st.nodes[d]!.get!.notified := h3 rfl
        cases l with
        | timeout ltime =>
          have hsubp : st.nodes[d]!.get!.submitted > 0 := by
            have := h2.2.2.2.2.2; mcomega
          have ht := htmo ⟨⟨rfl, htok⟩, hsubp⟩
          simp only at ht
          obtain ⟨htime, hif⟩ := ht
          by_cases hdue :
              st.nodes[d]!.get!.sent + st.nodes[d]!.get!.params.duration <
              (if ltime > st.nodes[d]!.get!.time then
                  ltime else st.nodes[d]!.get!.time)
          · simp only [hdue, ↓reduceIte] at hif
            exfalso
            apply hc'
            rw [hI']
            apply Finset.card_pos.mpr
            refine ⟨st.sched.time, (reqCreated_in _ _ _ _ _ _ _).mpr ?_⟩
            apply hif.2 ⟨by have := h2.2.2.2.2.2.1; mcomega, h2.1⟩ cnt dest
            exact ⟨hexp, hlow, h2.2.2.2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.2.2⟩
          · simp only [hdue, ↓reduceIte] at hif
            refine ⟨hif, fun hc => ?_⟩
            obtain ⟨_, hle, _⟩ := hc
            have : ltime ≤ (if ltime > st.nodes[d]!.get!.time then ltime
              else st.nodes[d]!.get!.time) := by split_ifs <;> mcomega
            mcomega
        | message created s m ps =>
          have hl := hloc ⟨⟨rfl, htok⟩, by simp⟩
          split_ifs at hl with hsq
          · exact ⟨hl.2, trivial⟩
          ·
            rcases hl.2.2 with hs' | hs'
            · exact ⟨hs', trivial⟩
            · exfalso
              have := h2.2.2.2.2.2.1
              mcomega
        | interrupt =>
          have hl := hloc ⟨⟨rfl, htok⟩, by simp⟩
          split_ifs at hl with hsq
          · exact ⟨hl.2, trivial⟩
          · rcases hl.2.2 with hs' | hs'
            · exact ⟨hs', trivial⟩
            · exfalso
              have := h2.2.2.2.2.2.1
              mcomega
      · rw [hnok hok]
        refine ⟨rfl, ?_⟩
        cases l with
        | timeout ltime =>
          rintro ⟨rfl, hle, _⟩
          exact absurd ⟨rfl, hsl, hss, hle⟩ hok
        | _ => trivial

theorem mc_timerMeasure_fst_le (st : FrontendNetwork.State)
    (src : NodeID) (n : FrontendImplementation.Node) (base : Nat) :
    (timerMeasure st src n base).1.1 ≤ base + 2 := by
  by_cases hA : st.sched.time < n.params.duration + n.sent + 1
  · rw [mc_timerMeasure_a st src n base hA]
  · by_cases hB : src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time
    · rw [mc_timerMeasure_b st src n base hA hB]; simp
    · rw [mc_timerMeasure_c st src n base hA hB]; simp

theorem mc_requestMeasure_bounds
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (src : NodeID)
    (cnt : FrontendAPI.Counter)
    (dest : NodeID) (h : Active st src cnt dest)
    (hn : st.nodes[src]!.get!.notified ≤ cnt) :
    3 * budget st.nodes[src]!.get! cnt + 1 ≤
      (requestMeasure codec st src cnt dest).1.1 ∧
    (requestMeasure codec st src cnt dest).1.1 ≤
      3 * budget st.nodes[src]!.get! cnt + 3 := by
  by_cases hc :
      (reqCreated codec (issuedAt st.nodes[src]!.get!.issued cnt) src cnt dest
      st.sched.pendingm).card > 0
  · rw [mc_requestMeasure_pend codec st src cnt dest h hn hc]; simp
  · rw [mc_requestMeasure_wait codec st src cnt dest h hn hc]
    have := mc_timerMeasure_fst st src st.nodes[src]!.get!
        (3 * budget st.nodes[src]!.get! cnt + 1)
    have := mc_timerMeasure_fst_le st src st.nodes[src]!.get!
        (3 * budget st.nodes[src]!.get! cnt + 1)
    omega

theorem requestCtx_notified {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (src : NodeID) (cnt : FrontendAPI.Counter) (dest : NodeID)
    (h : RequestCtx crypto addr codec cparams st tr src cnt dest) :
    st.nodes[src]!.get!.notified ≤ cnt := by
  obtain ⟨_, _, hen, _⟩ := h
  rw [requestEnabled_iff] at hen
  obtain ⟨hsl, hss, _, _, _, hexp, _⟩ := hen
  obtain ⟨hlenA, hsomeA, hnodeA⟩ := a_nodeAt codec cparams st src
  rw [hlenA] at hsl
  rw [hsomeA hsl] at hss
  rw [hnodeA ⟨hsl, hss⟩] at hexp
  exact hexp

theorem mc_requestMeasure_done
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (src : NodeID)
    (cnt : FrontendAPI.Counter)
    (dest : NodeID) (hn : ¬ st.nodes[src]!.get!.notified ≤ cnt) :
    requestMeasure codec st src cnt dest = ((0, 0), .stabilizeF) := by
  simp only [requestMeasure, hn, and_false, not_false_eq_true, ↓reduceIte]

theorem request_task {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (src : NodeID) (cnt : FrontendAPI.Counter) (dest : NodeID)
    (h : RequestCtx crypto addr codec cparams st tr src cnt dest) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := requestMeasure codec st src cnt dest
    let (amu', ctask') := requestMeasure codec st' src cnt dest
    Orders.NatNat amu' amu ∨
      (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  obtain ⟨hA, hexp, hA', hcin, hI', hB'⟩ :=
      requestCtx_facts crypto (addr := addr) codec cparams st tr src cnt dest h
  have hn := requestCtx_notified crypto (addr := addr) codec cparams st tr src
    cnt dest h
  by_cases hn' : ¬ (nextSt crypto addr codec st tr).nodes[src]!.get!.notified ≤
      cnt
  · have b1 := mc_requestMeasure_bounds codec st src cnt dest hA hn
    intro st'
    simp only [st']
    rw [mc_requestMeasure_done codec _ src cnt dest hn']
    revert b1
    rcases requestMeasure codec st src cnt dest with ⟨⟨a1, a2⟩, ctask⟩
    intro b1
    left; left
    simp only at b1 ⊢
    omega
  have hn' : (nextSt crypto addr codec st tr).nodes[src]!.get!.notified ≤ cnt :=
    not_not.mp hn'
  by_cases hlt : budget (nextSt crypto addr codec st tr).nodes[src]!.get! cnt <
      budget st.nodes[src]!.get! cnt
  · have b1 := mc_requestMeasure_bounds codec st src cnt dest hA hn
    have b2 := mc_requestMeasure_bounds codec (nextSt crypto addr codec st tr)
        src cnt dest hA' hn'
    intro st'
    simp only [st']
    revert b1 b2
    rcases requestMeasure codec st src cnt dest with ⟨⟨a1, a2⟩, ctask⟩
    rcases requestMeasure codec (nextSt crypto addr codec st tr) src cnt
        dest with ⟨⟨a1', a2'⟩, ctask'⟩
    intro b1 b2
    left; left
    simp only at b1 b2 ⊢
    omega
  · have hBe : budget (nextSt crypto addr codec st tr).nodes[src]!.get! cnt =
        budget st.nodes[src]!.get! cnt := by omega
    by_cases hc :
        (reqCreated codec (issuedAt st.nodes[src]!.get!.issued cnt) src cnt dest
        st.sched.pendingm).card > 0
    · exact request_phase0 crypto (addr := addr) codec cparams st tr src cnt dest h hA
          hn ⟨hA', hBe, hI'⟩ hn' hc
    · exact request_wait crypto (addr := addr) codec cparams st tr src cnt dest h hA hexp hcin
        hn ⟨hA', hBe, hI'⟩ hn' (by omega)

theorem mc_pick_some {T : Type} [Inhabited T] (xs : Finset T)
    (h : xs.card > 0) :
    (Set_.pick xs).isSome = true ∧ (Set_.pick xs).get! ∈ xs := by
  unfold Set_.pick
  simp only [h, ↓reduceDIte, Option.isSome_some, Option.get!_some, true_and]
  exact Classical.choose_spec (Finset.card_pos.mp h)

def ReplyCtx {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (k : NodeID × NodeID × FrontendAPI.Counter) : Prop :=
  Codec.Invertible codec ∧
  Invar crypto addr codec cparams st ∧
  AbstractFrontend.ReplyEnabled (aState codec cparams st) k.1 k.2.1 k.2.2 ∧
  ¬ AbstractFrontend.FairHelper (privateCall crypto codec) crypto
    (.replyF k.1 k.2.1 k.2.2) (aState codec cparams st)
      (aTrans crypto addr codec cparams st tr)

theorem replyAt_mem (codec : Codec.Bytes FrontendAPI.Message)
    (pm : Finset EnumeratedNetwork.MessageEvent)
    (k : NodeID × NodeID × FrontendAPI.Counter) (x : Nat)
    (e : EnumeratedNetwork.MessageEvent) :
    e ∈ replyAt codec pm k x ↔ e ∈ pm ∧ e.dest = k.2.1 ∧ e.src = k.1 ∧
      repKeyOf codec e.msg = some k ∧ e.created = x := by
  simp [replyAt]

theorem mc_reply_a (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (k : NodeID × NodeID × FrontendAPI.Counter)
    (h : ReplyActive codec st k)
    (hf : Set_.min_ (replyCreated codec st.sched.pendingm k) < st.sched.time) :
    replyMeasure codec st k =
      ((0, 0), if (Set_.pick (replyAt codec st.sched.pendingm k
          (Set_.min_ (replyCreated codec st.sched.pendingm k)))).isSome = true then
        .messageF (Set_.pick (replyAt codec st.sched.pendingm k
          (Set_.min_ (replyCreated codec st.sched.pendingm k)))).get!
      else .tickF) := by
  simp only [replyMeasure, h, not_true_eq_false, ↓reduceIte, hf]

theorem mc_reply_b (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (k : NodeID × NodeID × FrontendAPI.Counter)
    (h : ReplyActive codec st k)
    (hf : ¬ Set_.min_ (replyCreated codec st.sched.pendingm k) < st.sched.time) :
    replyMeasure codec st k = ((0, 1), .tickF) := by
  simp only [replyMeasure, h, not_true_eq_false, ↓reduceIte, hf]

theorem reply_task {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (k : NodeID × NodeID × FrontendAPI.Counter)
    (h : ReplyCtx crypto addr codec cparams st tr k) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := replyMeasure codec st k
    let (amu', ctask') := replyMeasure codec st' k
    Orders.NatNat amu' amu ∨
      (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  obtain ⟨h1, hinv, hen, hnf⟩ := h
  obtain ⟨-, -, hmem, hstab⟩ := hen
  have hRA : ReplyActive codec st k := by
    have hm : (replyReachOf codec st k).isSome = true := hmem
    rw [dl_replyReachOf_at] at hm
    split at hm
    · next hc => exact ⟨hstab, hc.1, hc.2⟩
    · cases hm
  obtain ⟨hstab2, htime', hkeep, hnew, -, -⟩ := net_stepK crypto (addr := addr) codec st tr
    hinv.2.2.2.1
  have hH := dl_honest_next tr hinv
  have hcr : ∀ e, e ∈ st.sched.pendingm → e.created ≤ st.sched.time :=
    hinv.2.1.2.1
  have hdel : ∀ e, e ∈ st.sched.pendingm → e.dest = k.2.1 → e.src = k.1 →
      repKeyOf codec e.msg = some k →
      ¬ ((match (generalizing := false) tr with
          | .local_ _ _ (.message ..) => True | _ => False) ∧
        e = removed tr) := by
    rintro e he hd hs hk ⟨hm, rfl⟩
    apply hnf
    have hok : EnumeratedNetwork.TransitionOk st tr := by
      rcases tr with g | ⟨dest, ctx, l⟩
      · exact hm.elim
      · cases l with
        | message c s m p =>
          simp only [removed] at hd
          rw [hd]
          exact ⟨hRA.2.1.1, hRA.2.1.2, trivial⟩
        | _ => exact hm.elim
    have hD := removed_delivers_reply crypto (addr := addr) codec cparams st tr k h1 hinv
      ⟨hm, hok⟩ ⟨he, hd, hs, hk⟩
    rcases tr with g | ⟨dest, ctx, l⟩
    · exact hm.elim
    · cases l with
      | message c s m p =>
        unfold AbstractFrontend.DeliversReplyAt at hD
        simp only [AbstractFrontend.FairHelper, aTrans_base] at hD ⊢
        exact fun _ => hD
      | _ => exact hm.elim
  have hsub : ∀ x, x ∈ replyCreated codec st.sched.pendingm k →
      x ∈ replyCreated codec (nextSt crypto addr codec st tr).sched.pendingm k := by
    intro x hx
    obtain ⟨e, he, hd, hs, hk, hc⟩ := (replyCreated_in codec _ k x).1 hx
    exact (replyCreated_in codec _ k x).2
      ⟨e, hkeep e ⟨he, hdel e he hd hs hk⟩, hd, hs, hk, hc⟩
  have hnewx : ∀ x, x ∈ replyCreated codec
      (nextSt crypto addr codec st tr).sched.pendingm k →
      x ∉ replyCreated codec st.sched.pendingm k → x = st.sched.time := by
    intro x hx hnx
    obtain ⟨e, he, hd, hs, hk, hc⟩ := (replyCreated_in codec _ k x).1 hx
    by_cases hold : e ∈ st.sched.pendingm
    · exact absurd ((replyCreated_in codec _ k x).2 ⟨e, hold, hd, hs, hk, hc⟩) hnx
    · rw [← hc]; exact hnew e ⟨he, hold⟩
  have hfm := Set_.min_mem _ hRA.2.2
  have hf' := hsub _ hfm
  have hRA' : ReplyActive codec (nextSt crypto addr codec st tr) k :=
    ⟨hstab2 hRA.1, (hH _).2 hRA.2.1, Finset.card_pos.mpr ⟨_, hf'⟩⟩
  have hle : Set_.min_ (replyCreated codec st.sched.pendingm k) ≤
      st.sched.time := by
    obtain ⟨e, he, -, -, -, hc⟩ := (replyCreated_in codec _ k _).1 hfm
    rw [← hc]; exact hcr e he
  have hmin' : Set_.min_ (replyCreated codec
      (nextSt crypto addr codec st tr).sched.pendingm k) =
      Set_.min_ (replyCreated codec st.sched.pendingm k) := by
    apply min_eq _ _ hf'
    intro y hy
    by_cases hy0 : y ∈ replyCreated codec st.sched.pendingm k
    · exact (min_le _ y hy0).2
    · rw [hnewx y hy hy0]; exact hle
  intro st'
  simp only [st']
  suffices key : Orders.NatNat (replyMeasure codec (nextSt crypto addr codec st tr) k).1
      (replyMeasure codec st k).1 ∨
      (¬ SimpleNetwork.Fair (replyMeasure codec st k).2 st tr ∧
        (replyMeasure codec st k).1 =
          (replyMeasure codec (nextSt crypto addr codec st tr) k).1 ∧
        (replyMeasure codec st k).2 =
          (replyMeasure codec (nextSt crypto addr codec st tr) k).2) by
    revert key
    rcases replyMeasure codec st k with ⟨amu, ctask⟩
    rcases replyMeasure codec (nextSt crypto addr codec st tr) k with ⟨amu', ctask'⟩
    exact id
  by_cases hlt : Set_.min_ (replyCreated codec st.sched.pendingm k) < st.sched.time
  · have hlt' : Set_.min_ (replyCreated codec
        (nextSt crypto addr codec st tr).sched.pendingm k) <
        (nextSt crypto addr codec st tr).sched.time := by
      rw [hmin', htime']; split_ifs <;> mcomega
    have hat : replyAt codec (nextSt crypto addr codec st tr).sched.pendingm k
        (Set_.min_ (replyCreated codec st.sched.pendingm k)) =
        replyAt codec st.sched.pendingm k
          (Set_.min_ (replyCreated codec st.sched.pendingm k)) := by
      ext e
      rw [replyAt_mem, replyAt_mem]
      constructor
      · rintro ⟨he, hd, hs, hk, hc⟩
        by_cases hold : e ∈ st.sched.pendingm
        · exact ⟨hold, hd, hs, hk, hc⟩
        · have := hnew e ⟨he, hold⟩
          rw [hc] at this
          omega
      · rintro ⟨he, hd, hs, hk, hc⟩
        exact ⟨hkeep e ⟨he, hdel e he hd hs hk⟩, hd, hs, hk, hc⟩
    rw [mc_reply_a codec st k hRA hlt, mc_reply_a codec _ k hRA' hlt', hmin', hat]
    right
    refine ⟨?_, rfl, rfl⟩
    have hne : (replyAt codec st.sched.pendingm k
        (Set_.min_ (replyCreated codec st.sched.pendingm k))).card > 0 := by
      obtain ⟨e, he, hd, hs, hk, hc⟩ := (replyCreated_in codec _ k _).1 hfm
      exact Finset.card_pos.mpr ⟨e, (replyAt_mem codec _ k _ e).2
        ⟨he, hd, hs, hk, hc⟩⟩
    obtain ⟨hs1, hs2⟩ := mc_pick_some _ hne
    simp only [hs1, ↓reduceIte]
    generalize (Set_.pick (replyAt codec st.sched.pendingm k
      (Set_.min_ (replyCreated codec st.sched.pendingm k)))).get! = e at hs2 ⊢
    obtain ⟨he, hd, hs, hk, -⟩ := (replyAt_mem codec _ k _ e).1 hs2
    intro hfair
    have hf := hfair he
    apply hdel e he hd hs hk
    rcases tr with g | ⟨d, ctx, l⟩
    · exact hf.elim
    · cases l with
      | message created s m ps =>
        refine ⟨trivial, ?_⟩
        obtain ⟨f1, f2, f3, f4, f5⟩ := hf
        obtain ⟨ec, ed, es, em, esg⟩ := e
        simp only at f1 f2 f3 f4 f5
        simp only [removed, f1, f2, f3, f4, f5]
      | _ => exact hf.elim
  · rw [mc_reply_b codec st k hRA hlt]
    by_cases htick : tr = .global .tick ∧
        EnumeratedNetwork.TickOk st.sched st.nodes.length
    · have hlt' : Set_.min_ (replyCreated codec
          (nextSt crypto addr codec st tr).sched.pendingm k) <
          (nextSt crypto addr codec st tr).sched.time := by
        rw [hmin', htime', ite_eq_left htick]; mcomega
      rw [mc_reply_a codec _ k hRA' hlt']
      left; right
      exact ⟨rfl, by simp⟩
    · have hlt' : ¬ Set_.min_ (replyCreated codec
          (nextSt crypto addr codec st tr).sched.pendingm k) <
          (nextSt crypto addr codec st tr).sched.time := by
        rw [hmin', htime', ite_eq_right htick]; exact hlt
      rw [mc_reply_b codec _ k hRA' hlt']
      right
      exact ⟨fun hf => htick ((mc_fair_tick st tr).mp hf), rfl, rfl⟩

theorem task_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (task : AbstractFrontend.Task) (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce) (h : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.NatNat interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measure_ (Invar crypto addr)
        FrontendImplementation.program
      (AbstractFrontend.Fair (privateCall crypto codec) crypto)
      (fun _ _ => True) task st tr := by
  have key : Invar crypto addr codec cparams st →
      ¬ AbstractFrontend.FairHelper (privateCall crypto codec) crypto task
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
    | requestF src cnt dest =>
      have hen : AbstractFrontend.RequestEnabled (aState codec cparams st)
          (aTrans crypto addr codec cparams st tr) src cnt dest := by
        by_contra hc; apply hf; intro h'; exact absurd h' hc
      have := request_task crypto (addr := addr) codec cparams st tr src cnt dest
          ⟨h, hinv, hen, hf⟩
      simpa only [measure_] using this
    | replyF replier issuer cnt =>
      have hen : AbstractFrontend.ReplyEnabled (aState codec cparams st)
          replier issuer cnt := by
        by_contra hc; apply hf; intro h'; exact absurd h' hc
      have := reply_task crypto (addr := addr) codec cparams st tr (replier, issuer, cnt)
          ⟨h, hinv, hen, hf⟩
      simpa only [measure_] using this
  simp only [ProofBuilder.ReducedConditionsTaskAt]
  intro ⟨hinv, _⟩
  by_cases hf : AbstractFrontend.FairHelper (privateCall crypto codec)
      crypto task
      (aState codec cparams st) (aTrans crypto addr codec cparams st tr)
  · left; exact hf
  · right; exact key hinv hf

end FrontendRemoveNetwork
