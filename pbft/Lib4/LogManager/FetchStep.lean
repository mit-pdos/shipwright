import Lib4.LogManager.FetchMeasure
import Lib4.LogManager.FetchRule

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LMFetch

open AbstractLogManager

variable {Private Nonce : Type}

structure Readings (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (priv : Private) : Prop where
  fetch : ∀ msg, pcall.fetch msg = fetchOf codec msg
  decision : ∀ msg, pcall.decision msg = decisionOf codec msg
  stablemsg : ∀ msg, pcall.stablemsg msg = stableOf codec msg
  ckvote : ∀ msg sigs, (pcall.ckvote priv msg sigs).isSome = true →
    ∃ voter craw, codec.dec msg = some (.checkpoint voter craw)

theorem Readings.fetch_excl {pcall : PrivateCall Private} {codec : Codec.Bytes Message}
    {priv : Private} (h : Readings pcall codec priv) {msg : Runtime.Message}
    {f : NodeID × SeqNum} (hf : pcall.fetch msg = some f) :
    pcall.decision msg = none ∧ pcall.stablemsg msg = none := by
  rw [h.fetch] at hf
  rw [h.decision, h.stablemsg]
  unfold fetchOf at hf
  unfold decisionOf stableOf
  split at hf
  · next a n heq => rw [heq]; exact ⟨rfl, rfl⟩
  · cases hf

theorem Readings.ckvote_excl {pcall : PrivateCall Private} {codec : Codec.Bytes Message}
    {priv : Private} (h : Readings pcall codec priv) {msg : Runtime.Message}
    {sigs : List Signature} (hv : (pcall.ckvote priv msg sigs).isSome = true) :
    pcall.stablemsg msg = none := by
  obtain ⟨v, c, hc⟩ := h.ckvote msg sigs hv
  rw [h.stablemsg]; unfold stableOf; rw [hc]

theorem staleAsker_stable {pcall : PrivateCall Private} {codec : Codec.Bytes Message}
    {priv : Private} (h : Readings pcall codec priv) (size : NodeID) (node : Node) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) (a : NodeID)
    (hs : staleAsker pcall priv size node id (.message msg sigs) = some a) :
    pcall.stablemsg msg = none := by
  unfold staleAsker at hs
  dsimp only at hs
  split_ifs at hs with h1 h2
  · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h1.1
    exact (h.fetch_excl hf).2
  · exact h.ckvote_excl h2.1

theorem get!_of_honest {T : Type} [Inhabited T] {nodes : List (Option T)} {i : NodeID}
    {n : T} (h : HonestNode nodes i n) : (nodes[i]!).get! = n := by
  unfold HonestNode at h
  have hi : i < nodes.length := (List.getElem?_eq_some_iff.1 h).1
  rw [getElem!_pos nodes i hi]
  rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.some.injEq] at h
  rw [h]; rfl

theorem honest_unique {T : Type} {nodes : List (Option T)} {i : NodeID} {n m : T}
    (h1 : HonestNode nodes i n) (h2 : HonestNode nodes i m) : n = m := by
  unfold HonestNode at h1 h2
  rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)

theorem nextNodes_get {N E T C : Type} [Inhabited N]
    (nn : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      NodeID → N → N)
    (st : ProofBuilder.AbstractState E N) (tr : AbstractNetwork.Transition C Nonce T)
    (i : NodeID) (n : N) (h : HonestNode st.nodes i n) :
    HonestNode (ProofBuilder.nextNodes nn st tr) i (nn st tr i n) := by
  have hi : i < st.nodes.length := (List.getElem?_eq_some_iff.1 h).1
  unfold HonestNode at h ⊢
  rw [List.getElem?_eq_getElem (by simpa [ProofBuilder.nextNodes] using hi)]
  rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.some.injEq] at h
  simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
  split <;> simp_all

noncomputable abbrev nextS (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (tr : Transition Private Nonce) :
    State Private :=
  ProofBuilder.next TickOk (nextBase pcall crypto codec) (nextNode pcall crypto codec) st tr

theorem next_local (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (dest : NodeID)
    (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition Private) :
    let tr : Transition Private Nonce := { base := .local_ dest ctx l, abs := abs }
    let st' := nextS pcall crypto codec st tr
    st'.time = st.time ∧ st'.delay = st.delay ∧ st'.stable = st.stable ∧
    st'.extra = nextBase pcall crypto codec st tr ∧
    (∀ i n, HonestNode st.nodes i n →
      HonestNode st'.nodes i (if i = dest then nextNodeLocal pcall crypto codec st tr n
        else n)) := by
  intro tr st'
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro i n hn
  have h := nextNodes_get (nextNode pcall crypto codec) st tr i n hn
  exact h

theorem nextBase_local (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (dest : NodeID) (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) (n : Node) (hn : HonestNode st.nodes dest n) :
    let e := nextBase pcall crypto codec st tr
    e.params = st.extra.params ∧
    e.clocks = nextClocks st tr ∧
    e.fetchreach = nextFetchreach pcall crypto codec st tr ∧
    e.decreach = nextDecreach pcall crypto codec st tr ∧
    e.stablereach = nextStablereach pcall crypto codec st tr := by
  intro e
  have : ∃ node, HonestNode st.nodes dest node := ⟨n, hn⟩
  simp only [e, nextBase, hb, this, not_true_eq_false, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem map_get_of {K V : Type} [DecidableEq K] (m : Dafny.Map K V) (k : K) (h : k ∈ m) (v : V)
    (hv : m.get? k = some v) : m.get k h = v := by
  have := Dafny.Map.get_eq_get? m k h
  rw [hv] at this; exact (Option.some.inj this).symm

theorem clocks_step (st : State Private) (dest : NodeID) (ctx : LogManagerAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition Private)
    (i : NodeID) :
    let cl := nextClocks st ({ base := .local_ dest ctx l, abs := abs } :
      Transition Private Nonce)
    let c0 := if h : i ∈ st.extra.clocks then st.extra.clocks.get i h else 0
    let c1 := if h : i ∈ cl then cl.get i h else 0
    c1 = c0 ∨ (i = dest ∧ ∃ t, l = .timeout t ∧ t ≤ st.time ∧ c0 < t ∧ c1 = t) := by
  intro cl c0 c1
  cases l with
  | interrupt => exact Or.inl rfl
  | message => exact Or.inl rfl
  | timeout t =>
    by_cases hc : t ≤ st.time ∧ (dest ∉ st.extra.clocks ∨
        ∃ h : dest ∈ st.extra.clocks, t > st.extra.clocks.get dest h)
    · have hcl : cl = st.extra.clocks.insert dest t := by
        simp only [cl, nextClocks, hc, and_self, ↓reduceIte]
      by_cases hi : i = dest
      · subst hi
        have h1 : c1 = t := by
          simp only [c1, hcl]
          rw [dif_pos (by simp)]
          exact map_get_of _ _ _ _ (by simp)
        rcases Nat.lt_or_ge c0 t with h2 | h2
        · exact Or.inr ⟨rfl, t, rfl, hc.1, h2, h1⟩
        · left; rw [h1]
          rcases hc.2 with h3 | ⟨h3, h4⟩
          · have e0 : c0 = 0 := by simp only [c0, h3, ↓reduceDIte]
            have := hc.1
            rw [e0] at h2 ⊢; lmfomega
          · have e0 : c0 = st.extra.clocks.get _ h3 := by simp only [c0, h3, ↓reduceDIte]
            rw [e0] at h2; lmfomega
      · left
        have hm : (i ∈ cl) ↔ (i ∈ st.extra.clocks) := by
          rw [hcl, Dafny.Map.mem_insert]; simp [hi]
        simp only [c1, c0]
        by_cases h0 : i ∈ st.extra.clocks
        · rw [dif_pos (hm.2 h0), dif_pos h0]
          refine map_get_of _ _ _ _ ?_
          simp only [hcl, Dafny.Map.get?_insert_of_ne _ _ _ _ hi]
          exact Dafny.Map.get_eq_get? _ _ _
        · rw [dif_neg (fun h => h0 (hm.1 h)), dif_neg h0]
    · left
      have hcl : cl = st.extra.clocks := by
        simp only [cl, nextClocks, hc, ↓reduceIte]
      simp only [c1, c0, hcl]

theorem keeps_mem {K V : Type} [DecidableEq K] [Inhabited V] {a b : Dafny.Map K V} {k : K}
    (hk : Keeps a b k) (h : k ∈ a) : k ∈ b ∧ b.get! k = a.get! k := by
  have h1 := Dafny.Map.get_eq_get? a k h
  have h2 := hk _ h1
  refine ⟨(Dafny.Map.mem_iff_get?_isSome b k).2 (by rw [h2]; rfl), ?_⟩
  unfold Dafny.Map.get!; rw [h1, h2]

theorem answered_at (pcall : PrivateCall Private) (priv : Private)
    (params : Parameters) (size : NodeID) (node : Node) (id : NodeID)
    (evt : Event) (now : Time) (h : NodeID)
    (hn : ¬ (staleAsker pcall priv size node id evt = some h ∧
      MayAnswer node params h now)) :
    (answered pcall priv params size node id evt now).get? h = node.answered.get? h := by
  unfold answered
  dsimp only
  split
  · next av hav =>
    split_ifs with hm
    · have : av ≠ h := fun he => hn ⟨by rw [hav, he], he ▸ hm⟩
      rw [Dafny.Map.get?_insert_of_ne _ _ _ _ (Ne.symm this)]
    · rfl
  · rfl

theorem mayAnswer_mono {node : Node} {params : Parameters} {d : NodeID}
    {t t' : Time} (h : MayAnswer node params d t) (ht : t ≤ t') :
    MayAnswer node params d t' := by
  unfold MayAnswer at *
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by lmfomega))

theorem stepNow_ge (st : State Private) (i : NodeID) (p : Time)
    (hle : ∀ id (h : id ∈ st.extra.clocks), st.extra.clocks.get id h ≤ st.time) :
    clockOf st i ≤ stepNow st i p := by
  unfold clockOf stepNow clockAt
  split
  · next hm =>
    have := hle i hm
    dsimp only
    split_ifs <;> lmfomega
  · exact Nat.zero_le _

theorem fair_lo (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (ctx : LogManagerAPI.Context) (abs : ExtraTransition Private)
    (asker holder : NodeID) (num : SeqNum) (hn : Node) (hh : HonestNode st.nodes holder hn)
    (an : Node) (ha : HonestNode st.nodes asker an)
    (created : Time) (src : NodeID) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce))
    (hl : num < hn.ledger.low)
    (hs : (pcall.stablemsg msg).isSome = true ∧ (pcall.stablemsg msg).get!.1 > num ∧
      StableDelivered pcall st.extra.priv an (pcall.stablemsg msg).get!) :
    FetchFair pcall crypto asker holder num st
      { base := .local_ asker ctx (.message created src msg presigs), abs := abs } := by
  intro _
  simp only
  refine ⟨trivial, ?_⟩
  rw [get!_of_honest hh, get!_of_honest ha]
  simp only [hl, ↓reduceIte, EnumeratedNetwork.transitionEvent]
  exact hs

theorem fair_hi (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (ctx : LogManagerAPI.Context) (abs : ExtraTransition Private)
    (asker holder : NodeID) (num : SeqNum) (hn : Node) (hh : HonestNode st.nodes holder hn)
    (created : Time) (src : NodeID) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce))
    (hl : ¬ num < hn.ledger.low) (hm : num ∈ hn.fetched)
    (hd : pcall.decision msg = some (num, (hn.fetched.get! num).1, (hn.fetched.get! num).2)) :
    FetchFair pcall crypto asker holder num st
      { base := .local_ asker ctx (.message created src msg presigs), abs := abs } := by
  intro _
  simp only
  refine ⟨trivial, ?_⟩
  rw [get!_of_honest hh]
  simp only [hl, ↓reduceIte, EnumeratedNetwork.transitionEvent]
  exact ⟨hm, hd⟩

def DlvAt (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce) (dest : NodeID)
    (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (asker holder : NodeID) (num : SeqNum) : Prop :=
  dest = holder ∧
    (match EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) with
      | .message msg _ => pcall.fetch msg = some (asker, num)
      | _ => False)

abbrev IsTimeout (l : EnumeratedNetwork.LocalTransition Nonce) : Prop :=
  match l with | .timeout _ => True | _ => False

theorem stepFacts (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (dest : NodeID)
    (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition Private) (asker holder : NodeID) (num : SeqNum)
    (rd : Readings pcall codec st.extra.priv)
    (hle : ∀ id (h : id ∈ st.extra.clocks), st.extra.clocks.get id h ≤ st.time)
    (hlive : ∃ n, HonestNode st.nodes dest n)
    (hfe : FetchEnabled st { base := .local_ dest ctx l, abs := abs } asker holder num)
    (hnf : ¬ FetchFair pcall crypto asker holder num st
      { base := .local_ dest ctx l, abs := abs }) :
    StepFacts st (nextS pcall crypto codec st { base := .local_ dest ctx l, abs := abs })
      asker holder num (DlvAt pcall crypto dest ctx l asker holder num) := by
  set evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) with hevt
  set T : Transition Private Nonce := { base := .local_ dest ctx l, abs := abs } with hT
  set st' := nextS pcall crypto codec st T with hst'
  obtain ⟨ht, hd, -, he, hnodes⟩ := next_local pcall crypto codec st dest ctx l abs
  obtain ⟨a, hn, ha, hh, hkeep, hask, hstab⟩ := hfe
  obtain ⟨dn, hdn⟩ := hlive
  obtain ⟨B1, B2, B3, B4, B5⟩ := nextBase_local pcall crypto codec st T dest ctx l rfl dn hdn
  have hfr' : ∀ k, st'.extra.fetchreach k = nextFetchreach pcall crypto codec st T k := by
    intro k; rw [he, B3]
  have hdr' : ∀ k, st'.extra.decreach k = nextDecreach pcall crypto codec st T k := by
    intro k; rw [he, B4]
  have hsr' : ∀ k, st'.extra.stablereach k = nextStablereach pcall crypto codec st T k := by
    intro k; rw [he, B5]
  have hcl' : st'.extra.clocks = nextClocks st T := by rw [he, B2]
  have hpar' : st'.extra.params = st.extra.params := by rw [he, B1]
  have hH0 : nodeOf st holder = hn := get!_of_honest hh
  have hHs : nodeOf st' holder =
      if holder = dest then nextNodeLocal pcall crypto codec st T hn else hn :=
    get!_of_honest (hnodes holder hn hh)
  have hH : (∃ x y, nodeOf st' holder = { hn with time := x, sent := y }) ∨
      (holder = dest ∧ ¬ IsTimeout l ∧
        nodeOf st' holder = nextNodeLocal pcall crypto codec st T hn) := by
    rw [hHs]
    by_cases hdh : holder = dest
    · rw [if_pos hdh]
      by_cases htm : IsTimeout l
      · left
        cases l with
        | timeout t =>
          simp only [nextNodeLocal, hT]
          split_ifs <;> exact ⟨_, _, rfl⟩
        | _ => exact htm.elim
      · exact Or.inr ⟨hdh, htm, rfl⟩
    · rw [if_neg hdh]; exact Or.inl ⟨hn.time, hn.sent, rfl⟩
  have hlow : lowOf st holder ≤ lowOf st' holder ∧
      (num ≥ lowOf st' holder → Keeps (nodeOf st holder).fetched
        (nodeOf st' holder).fetched num) := by
    unfold lowOf
    rw [hH0]
    rcases hH with ⟨_, _, hH⟩ | ⟨hd', hnt, hH⟩
    · rw [hH]; exact ⟨le_refl _, fun _ => Keeps.refl _ _⟩
    · rw [hH]
      obtain ⟨o1, o2, -⟩ := other_facts pcall crypto codec st dest ctx l abs hn num hnt
      exact ⟨o1, o2⟩
  have hclock : ∀ i, clockOf st' i = clockOf st i ∨ (i = dest ∧ ∃ t, l = .timeout t ∧
      t ≤ st.time ∧ clockOf st i < t ∧ clockOf st' i = t) := by
    intro i
    have := clocks_step st dest ctx l abs i
    unfold clockOf
    rw [hcl']
    exact this
  have hclockH : clockOf st holder ≤ clockOf st' holder := by
    rcases hclock holder with h1 | ⟨-, t, -, -, h2, h3⟩
    · rw [h1]
    · rw [h3]; exact Nat.le_of_lt h2
  have hasz : asker < st.nodes.length := (List.getElem?_eq_some_iff.1 ha).1
  have hstableDue : holder = dest → num < hn.ledger.low →
      (∀ msg sigs, evt = .message msg sigs → pcall.stablemsg msg = none) →
      SendsStable pcall crypto st T (asker, hn.ledger.low) →
      StableDue st' asker num := by
    intro hhd hl hns hss
    have := (stablereach_shape pcall crypto codec st T (asker, hn.ledger.low)).2 ⟨_, ha⟩
      (by
        rintro ⟨-, hs, -⟩
        revert hs
        simp only [hT]
        split
        · next msg sigs he =>
          rw [hns msg sigs he]; simp
        · simp)
      ⟨hstab, hss⟩
    obtain ⟨T', hT'⟩ := Option.isSome_iff_exists.1 this
    exact ⟨T', hn.ledger.low, hl, by rw [hsr']; exact hT'⟩
  refine
    { time := ht, delay := hd, params := hpar', low := hlow.1,
      fetched := ?_, clockH := hclockH, sr := ?_, ans := ?_, fr := ?_, dlvHi := ?_,
      dlvLo := ?_, dr := ?_, timer := ?_ }
  ·
    intro hm hge
    exact keeps_mem (hlow.2 hge) hm
  ·
    intro hl L T0 hL hT0
    rcases (stablereach_shape pcall crypto codec st T (asker, L)).1 ⟨_, ha⟩ T0 hT0 with
      ⟨hdl, hs, hge, hck⟩ | ⟨T', hT', he'⟩
    · exfalso; apply hnf
      simp only [hT] at hdl hs hge hck
      subst hdl
      revert hs hge hck
      split
      · next msg sigs he1 =>
        intro hs hge hck
        cases l with
        | message created src msg' presigs =>
          simp only [EnumeratedNetwork.transitionEvent] at he1
          obtain ⟨rfl, -⟩ := he1
          exact fair_lo pcall crypto st ctx abs dest holder num hn hh a ha created src
            msg presigs (by rw [← hH0]; exact hl)
            ⟨hs, by lmfomega, by rwa [get!_of_honest ha] at hck⟩
        | timeout t => simp [EnumeratedNetwork.transitionEvent] at he1
        | interrupt => simp [EnumeratedNetwork.transitionEvent] at he1
      · simp
    · exact ⟨T', hT', by rw [hsr']; exact he'⟩
  ·
    intro hl hns
    rw [hH0]
    rcases hH with ⟨_, _, hH⟩ | ⟨hd', hnt, hH⟩
    · rw [hH]; exact ⟨Iff.rfl, rfl⟩
    · rw [hH]
      obtain ⟨-, -, o3⟩ := other_facts pcall crypto codec st dest ctx l abs hn num hnt
      rw [o3]
      have hg := answered_at pcall st.extra.priv st.extra.params st.nodes.length
        hn dest evt (stepNow st dest hn.time) asker (by
          rintro ⟨hsa, hma⟩
          apply hns
          refine hstableDue hd' (by rw [← hH0]; unfold lowOf at hl; exact hl) ?_ ?_
          · intro msg sigs he1
            rw [he1] at hsa
            exact staleAsker_stable rd _ _ _ msg sigs asker hsa
          · refine Or.inl ?_
            simp only [SendsStableAns, hT]
            have hg1 : (st.nodes[dest]!).get! = hn := by
              rw [← hd']; exact get!_of_honest hh
            rw [hg1]
            exact ⟨hsa, hma, rfl⟩)
      refine ⟨?_, ?_⟩
      · rw [Dafny.Map.mem_iff_get?_isSome, Dafny.Map.mem_iff_get?_isSome, hg]
      · unfold Dafny.Map.get!; rw [hg]
  ·
    intro T0 hT0
    rcases (fetchreach_shape pcall crypto codec st T (asker, holder, num)).1 ⟨_, hh⟩ T0 hT0 with
      hdl | ⟨T', hT', he'⟩
    · exact Or.inr hdl
    · exact Or.inl ⟨T', hT', by unfold frOf; rw [hfr']; exact he'⟩
  ·
    intro hdl hge
    obtain ⟨hdh, hm⟩ := hdl
    revert hm
    split
    · next msg sigs he1 =>
      intro hf
      cases l with
      | message created src msg' presigs =>
        simp only [EnumeratedNetwork.transitionEvent] at he1
        obtain ⟨rfl, -⟩ := he1
        have hg1 : (st.nodes[dest]!).get! = hn := by rw [hdh]; exact get!_of_honest hh
        have hHs' : nodeOf st' holder = nextNodeLocal pcall crypto codec st
            { base := .local_ dest ctx (.message created src msg presigs), abs := abs } hn := by
          rw [hHs, if_pos hdh.symm]
        have hlow0 : num ≥ hn.ledger.low := by
          have h1 := hlow.1; have h2 := hge; unfold lowOf at h1 h2; rw [hH0] at h1; lmfomega
        obtain ⟨v, hv⟩ : ∃ v, (if h : num ∈ (store hn (ctx.fetched)).fetched then
            some ((store hn (ctx.fetched)).fetched.get num h)
            else ctx.decisionOf num) = some v := by
          by_cases hk : num ∈ (store hn (ctx.fetched)).fetched
          · exact ⟨_, dif_pos hk⟩
          · rw [dif_neg hk]
            rcases hkeep with h1 | h1 | h1
            · exact absurd (keeps_mem (store_keeps hn _ num).1 h1).1 hk
            · exact absurd h1 (Nat.not_lt.2 hlow0)
            · exact Option.isSome_iff_exists.1 (h1 hdh)
        have hfe' := dlv_fetched pcall crypto codec st dest ctx created src msg presigs abs
          hn asker num v hf hasz hlow0 hv (by rw [← hHs']; exact hge)
        rw [← hHs'] at hfe'
        have hm' : num ∈ (nodeOf st' holder).fetched :=
          (Dafny.Map.mem_iff_get?_isSome _ _).2 (by rw [hfe']; rfl)
        have hg' : (nodeOf st' holder).fetched.get! num = v := by
          unfold Dafny.Map.get!; rw [hfe']; rfl
        unfold drOf
        rw [if_pos hm', hg', hdr']
        refine (decreach_shape pcall crypto codec st T (asker, num, v)).2 ⟨_, ha⟩ ?_ ⟨hstab, ?_⟩
        · rintro ⟨-, hdd⟩
          simp only [hT, EnumeratedNetwork.transitionEvent] at hdd
          rw [(rd.fetch_excl hf).1] at hdd; cases hdd
        · simp only [SendsDecision, hT, EnumeratedNetwork.transitionEvent, hg1]
          refine ⟨hf, hasz, hlow0, ?_⟩
          simp only [answeredDecision, hg1]
          exact hv
      | timeout t => simp [EnumeratedNetwork.transitionEvent] at he1
      | interrupt => simp [EnumeratedNetwork.transitionEvent] at he1
    · intro h'; exact h'.elim
  ·
    intro hdl hl hmay
    obtain ⟨hdh, hm⟩ := hdl
    revert hm
    split
    · next msg sigs he1 =>
      intro hf
      have hg1 : (st.nodes[dest]!).get! = hn := by rw [hdh]; exact get!_of_honest hh
      have hl0 : num < hn.ledger.low := by unfold lowOf at hl; rw [hH0] at hl; exact hl
      refine hstableDue hdh.symm hl0 ?_ ?_
      · intro msg' sigs' he2
        rw [hevt, he1] at he2; cases he2
        exact (rd.fetch_excl hf).2
      · refine Or.inl ?_
        simp only [SendsStableAns, hT, hg1]
        refine ⟨?_, ?_, trivial⟩
        · show staleAsker pcall st.extra.priv st.nodes.length hn dest evt = some asker
          rw [hevt, he1]
          unfold staleAsker
          simp only [hf]
          rw [if_pos ⟨by simp, hasz, hl0⟩]; rfl
        · unfold MayOf at hmay
          rw [hH0] at hmay
          refine mayAnswer_mono hmay ?_
          rw [← hdh]
          exact stepNow_ge st dest _ hle
    · intro h'; exact h'.elim
  ·
    intro hge T0 hT0
    unfold drOf at hT0
    split_ifs at hT0 with hm
    obtain ⟨hm', hg'⟩ := keeps_mem (hlow.2 hge) hm
    have hlow0 : ¬ num < hn.ledger.low := by
      have h1 := hlow.1; have h2 := hge; unfold lowOf at h1 h2; rw [hH0] at h1; lmfomega
    rcases (decreach_shape pcall crypto codec st T
      (asker, num, (nodeOf st holder).fetched.get! num)).1 ⟨_, ha⟩ T0 hT0 with
      ⟨hda, hdd⟩ | ⟨T', hT', he'⟩
    · exfalso; apply hnf
      simp only [hT] at hda hdd
      subst hda
      revert hdd
      split
      · next msg sigs he1 =>
        intro hdd
        cases l with
        | message created src msg' presigs =>
          simp only [EnumeratedNetwork.transitionEvent] at he1
          obtain ⟨rfl, -⟩ := he1
          rw [hH0] at hm hdd
          exact fair_hi pcall crypto st ctx abs dest holder num hn hh created src msg
            presigs hlow0 hm hdd
        | timeout t => simp [EnumeratedNetwork.transitionEvent] at he1
        | interrupt => simp [EnumeratedNetwork.transitionEvent] at he1
      · simp
    · refine ⟨T', hT', ?_⟩
      unfold drOf
      rw [if_pos hm', hg', hdr']; exact he'
  ·
    intro hfr0 hfr1
    have hA0 : nodeOf st asker = a := get!_of_honest ha
    have hAs : nodeOf st' asker =
        if asker = dest then nextNodeLocal pcall crypto codec st T a else a :=
      get!_of_honest (hnodes asker a ha)
    have hdue0 : dueOf st asker = a.sent + st.extra.params.duration + 1 := by
      unfold dueOf; rw [hA0]
    by_cases had : asker = dest
    · have hda : dn = a := honest_unique (had ▸ hdn) ha
      subst hda
      rw [if_pos had] at hAs
      obtain ⟨hb, htk, hbh⟩ := hask had.symm
      by_cases hto : ∃ t, l = .timeout t
      · obtain ⟨t, rfl⟩ := hto
        have hnd : ¬ (t ≤ st.time ∧ DueAt st.extra.params dn t) := by
          rintro ⟨h1, h2⟩
          have hi := (fetchreach_shape pcall crypto codec st T (asker, holder, num)).2.1 ⟨_, hh⟩
            (by rintro ⟨-, hx⟩; simp [hT, EnumeratedNetwork.transitionEvent] at hx)
            ⟨hstab, ?_⟩
          · unfold frOf at hfr1; rw [hfr' (asker, holder, num)] at hfr1; rw [hfr1] at hi
            cases hi
          · have hg1 : (st.nodes[dest]!).get! = dn := by
              rw [← had]; exact get!_of_honest ha
            simp only [SendsFetch, hT, hg1]
            refine ⟨had, hb.symm, Or.inl ⟨⟨htk, h1, h2⟩, hbh⟩⟩
        have hsent : (nodeOf st' asker).sent = (nodeOf st asker).sent := by
          rw [hA0, hAs]
          simp only [nextNodeLocal, hT]
          by_cases hTk : ¬ Ticks dn ctx ∨ t > st.time
          · rw [if_pos hTk]
          · rw [if_neg hTk]
            have hle' : t ≤ st.time := Nat.le_of_not_lt (fun h' => hTk (Or.inr h'))
            have hdue : ¬ (dn.sent + st.extra.params.duration <
                (if t > dn.time then t else dn.time)) :=
              fun h2 => hnd ⟨hle', h2⟩
            simp only [decide_eq_true_eq, hdue, ↓reduceIte]
        refine ⟨hsent, ?_⟩
        rcases hclock asker with h1 | ⟨-, t', ht', h2, h3, h4⟩
        · exact Or.inl h1
        · obtain rfl : t = t' := by cases ht'; rfl
          rw [h4]
          refine Or.inr ⟨h3, ?_⟩
          rw [hdue0]
          have : ¬ DueAt st.extra.params dn t := fun hd' => hnd ⟨h2, hd'⟩
          unfold DueAt at this
          split_ifs at this <;> lmfomega
      · have hnt : ¬ IsTimeout l := by
          intro h'; apply hto; cases l with
          | timeout t => exact ⟨t, rfl⟩
          | _ => exact h'.elim
        have hsent : (nodeOf st' asker).sent = (nodeOf st asker).sent := by
          rw [hA0, hAs]
          have hnt' : ∀ t, l ≠ .timeout t := by rintro t rfl; exact hnt trivial
          exact (lm_ts_nt pcall crypto codec st dest ctx l abs dn hnt').2
        refine ⟨hsent, ?_⟩
        rcases hclock asker with h1 | ⟨-, t', ht', -⟩
        · exact Or.inl h1
        · exact absurd ⟨t', ht'⟩ hto
    · have hsent : (nodeOf st' asker).sent = (nodeOf st asker).sent := by
        rw [hAs, if_neg had, hA0]
      refine ⟨hsent, ?_⟩
      rcases hclock asker with h1 | ⟨h2, -⟩
      · exact Or.inl h1
      · exact absurd h2 had

end LMFetch
