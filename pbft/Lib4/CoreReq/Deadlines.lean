import Lib4.CoreReq.Query
import Lib4.CoreReq.NodeNext

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

theorem min_add_ (xs : Finset Nat) (ys : Finset Nat) (t : Nat)
    (h : ys = xs ∪ {t}) : Set_.min_ ys =
      (if xs.card > 0 ∧ Set_.min_ xs < t then Set_.min_ xs else t) := by
  subst h
  split
  next hc =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hc.1
    have hm := Set_.min_le_and_mem xs x hx
    apply Set_.min_eq_of_forall_le _ _ (by simp [hm.2])
    intro y hy
    simp only [Finset.mem_union, Finset.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact (Set_.min_le_and_mem xs y hy).1
    · omega
  next hc =>
    apply Set_.min_eq_of_forall_le _ _ (by simp)
    intro y hy
    simp only [Finset.mem_union, Finset.mem_singleton] at hy
    rcases hy with hy | rfl
    · have := Set_.min_le_and_mem xs y hy
      have : xs.card > 0 := Finset.card_pos.mpr ⟨y, hy⟩
      omega
    · exact le_refl _

def Plain (codec : Codec.Bytes Message) (txs : Finset Tx) : Prop :=
  ∀ tx, tx ∈ txs → (AbstractCoreReq.epochCertOf codec tx.msg).isNone = true

theorem plain_msg (codec : Codec.Bytes Message)
    (m : Message) (h1 : Codec.Invertible codec)
    (h2 : match m with | .epochCert _ _ => False | _ => True) :
    (AbstractCoreReq.epochCertOf codec (codec.enc m)).isNone = true := by
  unfold AbstractCoreReq.epochCertOf
  rw [decodes codec m h1]
  cases m <;> simp_all

theorem plain_relay (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (expected : CoreAPI.ExpectedQ) (i : Nat)
    (h : Codec.Invertible codec) :
    Plain codec (relayTxs codec node expected i) := by
  induction hn :
      node.arrivals.length - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    intro tx htx
    rw [relayTxs] at htx
    by_cases hi : i ≥ node.arrivals.length
    · simp [hi] at htx
    · simp only [hi, ↓reduceDIte, Finset.mem_union] at htx
      rcases htx with htx | htx
      · split_ifs at htx
        · simp only [Finset.mem_singleton] at htx
          subst htx
          exact plain_msg codec _ h trivial
        · simp at htx
      · exact ih (n - 1) (by omega) (i + 1) (by omega) tx htx

theorem gossip_form (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (h : Codec.Invertible codec) :
    AbstractCoreReq.epochCertOf codec (gossipMsg codec node) =
      some (node.epoch, node.ecert) := by
  unfold AbstractCoreReq.epochCertOf gossipMsg
  rw [decodes codec _ h]

theorem mc_gossip_mem (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (h : Codec.Invertible codec) :
    ∀ tx, tx ∈ gossipTxs codec node →
      AbstractCoreReq.epochCertOf codec tx.msg = some (node.epoch, node.ecert) := by
  intro tx htx
  simp only [gossipTxs, allTxs, Dafny.Set.mem_ofFn] at htx
  obtain ⟨d, _, rfl⟩ := htx
  exact gossip_form codec node h

def StepTicks (n : CoreReqImplementation.Node)
    (ctx : CoreReqAPI.Context) (ltime : Time) : Prop :=
  ¬ Idle n ctx ∧
    n.sent + n.params.duration < (if ltime > n.time then ltime else n.time)

def StepGossips {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State)
    (tr : Transition Nonce) : Prop :=
  match tr with
  | .local_ dest ctx l =>
    let n := st.nodes[dest]!.get!
    match l with
    | .timeout ltime => StepTicks n ctx ltime ∧ n.epoch > 0 ∧ n.held.size > 0
    | _ => (stepHandle crypto codec st tr).1.epoch > n.epoch
  | .global _ => False

theorem mc_step_txs_forms_other {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State) (dest : Nat) (ctx : CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hnt : match l with | .timeout _ => False | _ => True)
    (h1 : Codec.Invertible codec)
    (hsz : st.nodes[dest]!.get!.params.size = st.nodes.length)
    (hnet : NetSys (below st.nodes.length)
      (stepInput crypto st (.local_ dest ctx l)).sys) :
    let tr : Transition Nonce := .local_ dest ctx l
    let h := stepHandle crypto codec st tr
    (∀ tx, tx ∈ h.2 ∧ (AbstractCoreReq.epochCertOf codec tx.msg).isSome =
      true → StepGossips crypto codec st tr ∧
      AbstractCoreReq.epochCertOf codec tx.msg =
        some (h.1.epoch, h.1.ecert)) ∧
    (StepGossips crypto codec st tr → ∀ d : Nat, d < st.nodes.length →
      ({ dest := d, msg := gossipMsg codec h.1, sigs := [] } :
          Tx) ∈ h.2) ∧
    AbstractCoreReq.epochCertOf codec (gossipMsg codec h.1) =
        some (h.1.epoch, h.1.ecert) := by
  intro tr
  have hev : match (stepInput crypto st tr).evt with
      | .timeout _ => False | _ => True := by
    cases l <;> first | exact hnt.elim | trivial
  have hSG : StepGossips crypto codec st tr ↔
      (stepHandle crypto codec st tr).1.epoch > st.nodes[dest]!.get!.epoch := by
    cases l <;> first | exact hnt.elim | exact Iff.rfl
  simp only [hSG]
  have hO :=
      handle_other_below codec st.nodes[dest]!.get! (stepInput crypto st tr) hev
        hnet hsz
  dsimp only at hO
  have hIF := install_fields (preM codec st.nodes[dest]!.get!
      (stepInput crypto st tr)) ((stepInput crypto st tr).ctx.installed ())
  dsimp only at hIF
  have hepo : (stepHandle crypto codec st tr).1.epoch =
      (preM codec st.nodes[dest]!.get! (stepInput crypto st tr)).epoch ∧
      (stepHandle crypto codec st tr).1.ecert =
      (preM codec st.nodes[dest]!.get! (stepInput crypto st tr)).ecert := by
    simp only [stepHandle, tr]
    rw [hO.1]
    exact ⟨hIF.2.1, hIF.2.2.1⟩
  have hout : (stepHandle crypto codec st tr).2 =
      otherTxs codec st.nodes[dest]!.get! (stepInput crypto st tr) := by
    simp only [stepHandle, tr]
    rw [hO.2]
    have henv : (stepInput crypto st tr).env = ∅ := rfl
    rw [henv, Finset.empty_union]
  have hpar := preM_params codec st.nodes[dest]!.get! (stepInput crypto st tr)
  have hgm : gossipMsg codec (stepHandle crypto codec st tr).1 =
      gossipMsg codec (preM codec st.nodes[dest]!.get!
        (stepInput crypto st tr)) := by
    simp only [gossipMsg, hepo.1, hepo.2]
  rw [hout, hgm, hepo.1, hepo.2]
  unfold otherTxs
  dsimp only
  generalize preM codec st.nodes[dest]!.get! (stepInput crypto st tr) = P at *
  have hpsz : P.params.size = st.nodes.length := by rw [hpar, hsz]
  refine ⟨fun tx ⟨htx, _⟩ => ?_, fun hg d hd2 => ?_, gossip_form codec P h1⟩
  · split at htx
    · exact ⟨‹_›, mc_gossip_mem codec P h1 tx htx⟩
    · simp at htx
  · simp only [hg, ↓reduceIte, gossipTxs, allTxs, Dafny.Set.mem_ofFn]
    exact ⟨d, by rw [hpsz]; exact hd2, rfl⟩

theorem step_txs_forms {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State)
    (tr : Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st)
    (h3 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    match tr with
    | .local_ _ _ _ =>
      let h := stepHandle crypto codec st tr
      (∀ tx, tx ∈ h.2 ∧ (AbstractCoreReq.epochCertOf codec tx.msg).isSome =
        true → StepGossips crypto codec st tr ∧
        AbstractCoreReq.epochCertOf codec tx.msg =
          some (h.1.epoch, h.1.ecert)) ∧
      (StepGossips crypto codec st tr → ∀ d : Nat, d < st.nodes.length →
        ({ dest := d, msg := gossipMsg codec h.1, sigs := [] } :
            Tx) ∈ h.2) ∧
      AbstractCoreReq.epochCertOf codec (gossipMsg codec h.1) =
          some (h.1.epoch, h.1.ecert)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  obtain ⟨-, hd, hs, hle⟩ := h3
  have hsz := (h2.nodes dest ⟨hd, hs⟩).size
  have hnet := stepInput_netSys crypto st (.local_ dest ctx l)
  dsimp only
  generalize hH : stepHandle crypto codec st (.local_ dest ctx l) = H
  cases l with
  | timeout ltime =>
    have hT := handle_timeout_below codec st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx (.timeout ltime))) trivial hnet hsz
    simp only [stepInput, EnumeratedNetwork.transitionEvent] at hT
    simp only [stepHandle, stepInput, EnumeratedNetwork.transitionEvent] at hH
    rw [hH] at hT
    simp only [StepGossips, StepTicks]
    generalize st.nodes[dest]!.get! = node at *
    by_cases hi : Idle node ctx
    · simp only [hi, ↓reduceIte, not_true_eq_false, false_and] at hT ⊢
      rw [hT]
      refine ⟨fun tx ⟨htx, _⟩ => by simp at htx, fun hf => hf.elim, ?_⟩
      exact gossip_form codec node h1
    · simp only [hi, ↓reduceIte, not_false_eq_true, true_and] at hT ⊢
      rw [hT]
      obtain ⟨n1, hS⟩ : ∃ n1 : CoreReqImplementation.Node,
          CoreReqImplementation.suspect node ctx.expected
            (if ltime > node.time then ltime else node.time) =
          { node with suspected := n1.suspected } :=
        ⟨_, suspect_fields node ctx.expected _⟩
      simp only [hS]
      rw [Finset.empty_union]
      have hGn := gossip_form codec node h1
      have hgm : ∀ (T S : Nat), gossipMsg codec
            { node with suspected := n1.suspected, time := T, sent := S } =
            gossipMsg codec node := fun _ _ => rfl
      rw [hgm]
      obtain ⟨T, hTX⟩ : ∃ T : Time,
          (if ltime > node.time then ltime else node.time) = T := ⟨_, rfl⟩
      simp only [hTX]
      unfold timeoutTxs
      by_cases hdue : node.sent + node.params.duration < T
      · simp only [hdue, true_and, ↓reduceIte]
        have hRl : Plain codec (relayTxs codec node ctx.expected 0) :=
          plain_relay codec node ctx.expected 0 h1
        have hnone : ∀ {α : Type} (o : Option α), o.isNone = true →
            o.isSome = true → False := by
          intro α o h1 h2; cases o <;> simp at h1 h2
        refine ⟨fun tx ⟨htx, hk⟩ => ?_, fun hg d hd2 => ?_, hGn⟩
        · simp only [Finset.mem_union] at htx
          rcases htx with htx | htx
          · split at htx
            · exact ⟨‹_›, mc_gossip_mem codec node h1 tx htx⟩
            · simp at htx
          · exact (hnone _ (hRl tx htx) hk).elim
        · simp only [Finset.mem_union]
          left
          simp only [hg.1, hg.2, and_self, ↓reduceIte, gossipTxs, allTxs,
            Dafny.Set.mem_ofFn]
          exact ⟨d, by rw [hsz]; exact hd2, rfl⟩
      · simp only [hdue, false_and, ↓reduceIte, Finset.union_empty]
        refine ⟨fun tx ⟨htx, _⟩ => by simp at htx, fun hf => hf.elim, hGn⟩
  | interrupt =>
    subst hH
    exact mc_step_txs_forms_other crypto codec st dest ctx .interrupt trivial h1
        hsz hnet
  | message created src msg presigs =>
    subst hH
    exact mc_step_txs_forms_other crypto codec st dest ctx
      (.message created src msg presigs) trivial h1 hsz hnet

theorem step_abstract {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (h1 : Invar crypto addr codec cparams st)
    (h2 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    match tr with
    | .local_ dest _ _ =>
      let ast := aState codec cparams st
      let atr := aTrans crypto addr codec cparams st tr
      let pcall := privateCall crypto codec
      let n := st.nodes[dest]!.get!
      let anode := interpretNodeHelper codec n
      let h := stepHandle crypto codec st tr
      ast.nodes[dest]! = some anode ∧
      AbstractCoreReq.nextNodeLocal pcall crypto codec ast atr anode =
        interpretNodeHelper codec h.1 ∧
      (∀ (e : Nat) (c : ViewProof),
        AbstractCoreReq.Gossips pcall crypto codec ast atr e c ↔
          (StepGossips crypto codec st tr ∧ e = h.1.epoch ∧ c = h.1.ecert))
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨-, hok⟩ := h2
  have hd : dest < st.nodes.length := hok.1
  have hs : st.nodes[dest]!.isSome = true := hok.2.1
  have hinv := mc_nodeInvarAt h1 dest hd hs
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hNN : interpretNodeHelper codec
      (stepHandle crypto codec st (.local_ dest ctx l)).1 =
      AbstractCoreReq.nextNodeLocal (privateCall crypto codec) crypto codec
        (aState codec cparams st)
          (aTrans crypto addr codec cparams st (.local_ dest ctx l))
        (interpretNodeHelper codec st.nodes[dest]!.get!) := by
    cases l with
    | timeout t => exact node_next_timeout crypto (addr := addr) codec cparams st _
                    h1 ⟨trivial, hok⟩
    | interrupt =>
       exact node_next_other crypto (addr := addr) codec cparams st _ h1 ⟨trivial, hok⟩
    | message c s m p =>
       exact node_next_other crypto (addr := addr) codec cparams st _ h1 ⟨trivial, hok⟩
  have hA : (aState codec cparams st).nodes[dest]! =
      some (interpretNodeHelper codec st.nodes[dest]!.get!) := by
    rw [mc_a_nodes_getElem!]
    cases hc : st.nodes[dest]! with
    | none => simp [hc] at hs
    | some n => rfl
  have hAg : (aState codec cparams st).nodes[dest]!.get! =
      interpretNodeHelper codec st.nodes[dest]!.get! := by rw [hA]; rfl
  have hTD : ∀ t, l = .timeout t →
      (AbstractCoreReq.TicksDue (aState codec cparams st)
      (aTrans crypto addr codec cparams st (.local_ dest ctx l))
      (interpretNodeHelper codec st.nodes[dest]!.get!) ↔
      StepTicks st.nodes[dest]!.get! ctx t) := by
    intro t ht
    subst ht
    simp only [AbstractCoreReq.TicksDue, hb, StepTicks, AbstractCoreReq.DueAt]
    rw [tr_ticks_iff codec _ ctx]
    have hT : t ≤ (aState codec cparams st).time := hok.2.2
    have hdur : (aState codec cparams st).extra.params.duration =
        st.nodes[dest]!.get!.params.duration := hinv.duration.symm
    simp only [hdur, not_not]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hT, h.2⟩⟩
  simp only
  refine ⟨hA, hNN.symm, ?_⟩
  · intro e c
    simp only [AbstractCoreReq.Gossips, hb, hAg, ← hNN, StepGossips]
    have he : (interpretNodeHelper codec
        (stepHandle crypto codec st (.local_ dest ctx l)).1).epoch =
        (stepHandle crypto codec st (.local_ dest ctx l)).1.epoch := rfl
    have hc : (interpretNodeHelper codec
        (stepHandle crypto codec st (.local_ dest ctx l)).1).ecert =
        (stepHandle crypto codec st (.local_ dest ctx l)).1.ecert := rfl
    have he0 : (interpretNodeHelper codec st.nodes[dest]!.get!).epoch =
        st.nodes[dest]!.get!.epoch := rfl
    rw [he, hc, he0]
    cases l with
    | timeout t =>
      rw [hTD t rfl]
      simp only [not_true_eq_false, false_and, false_or]
      have hsz : (interpretNodeHelper codec st.nodes[dest]!.get!).held.size > 0 ↔
          st.nodes[dest]!.get!.held.size > 0 :=
        (KeyMap.size_pos_iff_toMap _).symm
      rw [hsz]
      tauto
    | interrupt =>
      simp only [AbstractCoreReq.TicksDue, hb, not_false_eq_true, true_and,
          false_and, or_false]
      tauto
    | message c s m p =>
      simp only [AbstractCoreReq.TicksDue, hb, not_false_eq_true, true_and,
          false_and, or_false]
      tauto

private theorem dl_get_q {K V : Type} [DecidableEq K] [Inhabited V]
    (m m' : Dafny.Map K V) (k : K)
    (h1 : k ∈ m ↔ k ∈ m') (h2 : k ∈ m' → m.get! k = m'.get! k) : m.get? k =
      m'.get? k := by
  cases hc : m'.get? k with
  | none =>
    have : k ∉ m' := by rw [Dafny.Map.mem_iff_get?_isSome, hc]; simp
    rw [Dafny.Map.get?_eq_none_iff]; exact fun h => this (h1.1 h)
  | some v =>
    have hm' : k ∈ m' := by rw [Dafny.Map.mem_iff_get?_isSome, hc]; rfl
    have hm : k ∈ m := h1.2 hm'
    have := h2 hm'
    simp only [Dafny.Map.get!, hc, Option.get!_some] at this
    obtain ⟨w, hw⟩ :=
        Option.isSome_iff_exists.mp ((Dafny.Map.mem_iff_get?_isSome _ _).1 hm)
    rw [hw] at this ⊢
    simp only [Option.get!_some] at this
    rw [this]

private theorem dl_honest_next {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes Message}
    {cparams : List (Option CoreAPI.Parameters)}
    {st : State} (tr : Transition Nonce)
    (h : Invar crypto addr codec cparams st) (i : Nat) :
    HonestAt (nextSt crypto addr codec st tr).nodes i ↔ HonestAt st.nodes i := by
  have hI := invar_next crypto (addr := addr) codec cparams st tr h
  simp only at hI
  simp only [HonestAt, hI.2.1]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (hI.2.2.1 i h1) ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (hI.2.2.1 i h1).symm ▸ h2⟩

private theorem dl_clocks_get (st : State) (i : Nat) :
    (clocksOf st).get? i =
      if HonestAt st.nodes i then st.sched.donet.get? i else none := by
  simp [clocksOf, Dafny.Map.get?_filter]

theorem clocks_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (h : Invar crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    if
      (match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                      | .global _ => False) then
      clocksOf st' = AbstractCoreReq.nextClocks (aState codec cparams st)
          (aTrans crypto addr codec cparams st tr)
    else
      clocksOf st' = clocksOf st := by
  intro st'
  have hN := dl_net_step crypto (addr := addr) codec st tr h.dir
  simp only at hN
  obtain ⟨-, -, -, hN4, hN5⟩ := hN
  have hH := dl_honest_next tr h
  have hc' : ∀ i, (clocksOf st').get? i =
      if HonestAt st.nodes i then st'.sched.donet.get? i else none := by
    intro i; rw [dl_clocks_get]
    by_cases hi : HonestAt st.nodes i
    · rw [ite_eq_left ((hH i).2 hi), ite_eq_left hi]
    · rw [ite_eq_right (fun h' => hi ((hH i).1 h')), ite_eq_right hi]
  have hsame : ∀ i, ¬ (match tr with
      | .local_ dest _ (.timeout time) => dest = i ∧ time ≤ st.sched.time
      | _ => False) → st'.sched.donet.get? i = st.sched.donet.get? i := by
    intro i hi
    have := hN4 i hi
    exact dl_get_q _ _ i this.1 this.2
  have hstay : (∀ i, HonestAt st.nodes i → st'.sched.donet.get? i =
      st.sched.donet.get? i) → clocksOf st' = clocksOf st := by
    intro hall
    apply Dafny.Map.ext; intro i
    rw [hc', dl_clocks_get]
    by_cases hi : HonestAt st.nodes i
    · rw [ite_eq_left hi, ite_eq_left hi, hall i hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
  rcases tr with g | ⟨dest, ctx, l⟩
  · simp only [↓reduceIte]
    exact hstay (fun i _ => hsame i (fun h' => h'.elim))
  simp only
  by_cases hhon : HonestAt st.nodes dest
  · rw [ite_eq_left hhon]
    simp only [AbstractCoreReq.nextClocks, mc_aTrans_base]
    cases l with
    | timeout t =>
      simp only
      by_cases ht : t ≤ st.sched.time
      · have h5 := hN5 ht
        have hmem : dest ∈ (aState codec cparams st).extra.clocks ↔
            dest ∈ st.sched.donet := by
          show dest ∈ clocksOf st ↔ _
          simp [clocksOf, hhon]
        have hcond : (t ≤ (aState codec cparams st).time ∧
            (dest ∉ (aState codec cparams st).extra.clocks ∨
              ∃ h : dest ∈ (aState codec cparams st).extra.clocks,
                t > (aState codec cparams st).extra.clocks.get dest h)) ↔
            (dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest) := by
          have hT : (aState codec cparams st).time = st.sched.time := rfl
          have hg : ∀ hm : dest ∈ (aState codec cparams st).extra.clocks,
              (aState codec cparams st).extra.clocks.get dest hm =
                st.sched.donet.get! dest := by
            intro hm
            rw [Dafny.Map.get_eq_get!]
            show (clocksOf st).get! dest = _
            simp [Dafny.Map.get!, dl_clocks_get, hhon]
          rw [hT]
          constructor
          · rintro ⟨-, h1 | ⟨hm, h2⟩⟩
            · exact Or.inl (fun h' => h1 (hmem.2 h'))
            · right; rwa [hg hm] at h2
          · rintro (h1 | h2)
            · exact ⟨ht, Or.inl (fun h' => h1 (hmem.1 h'))⟩
            · by_cases hm : dest ∈ st.sched.donet
              · exact ⟨ht, Or.inr ⟨hmem.2 hm, by rw [hg]; exact h2⟩⟩
              · exact ⟨ht, Or.inl (fun h' => hm (hmem.1 h'))⟩
        by_cases hc : dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest
        · rw [ite_eq_left (hcond.2 hc)]
          rw [ite_eq_left hc] at h5
          apply Dafny.Map.ext; intro i
          rw [hc', h5, Dafny.Map.get?_insert_eq, Dafny.Map.get?_insert_eq]
          by_cases hi : i = dest
          · subst hi; rw [ite_eq_left hhon, ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right hi, ite_eq_right hi]
            show _ = (clocksOf st).get? i
            rw [dl_clocks_get]
        · rw [ite_eq_right (fun h' => hc (hcond.1 h'))]
          rw [ite_eq_right hc] at h5
          apply Dafny.Map.ext; intro i
          rw [hc', h5]
          exact (dl_clocks_get st i).symm
      · rw [ite_eq_right (fun h' => ht h'.1)]
        exact hstay (fun i _ => hsame i (fun h' => ht h'.2))
    | interrupt => exact hstay (fun i _ => hsame i (fun h' => h'.elim))
    | message c s m p => exact hstay (fun i _ => hsame i (fun h' => h'.elim))
  · rw [ite_eq_right hhon]
    apply hstay
    intro i hi
    apply hsame
    cases l with
    | timeout t =>
      rintro ⟨rfl, -⟩
      exact hhon hi
    | _ => exact fun h' => h'.elim

private theorem dl_opt_get {V : Type} [Inhabited V] (x : Option V)
    (h : x.isSome = true) : x.get h = x.get! := by
  cases x with
  | none => simp at h
  | some v => rfl

private theorem dl_opt_mem_get {K V : Type} [Inhabited V] (m : K → Option V)
    (k : K) (r : Option V)
    (h : m k = r) : (Dafny.IMap.Mem m k ↔ r.isSome = true) ∧
    (∀ h : Dafny.IMap.Mem m k, Dafny.IMap.get m k h = r.get!) := by
  subst h
  refine ⟨Iff.rfl, fun hm => ?_⟩
  simp only [Dafny.IMap.get]
  exact dl_opt_get (m k) hm

private theorem dl_aTrans_abs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce) :
    (aTrans crypto addr codec cparams st tr).abs.learn =
      learnOf codec (nextSt crypto addr codec st tr) := rfl

private theorem dl_win (m t dl : Nat) (h1 : m ≤ t) (h2 : t ≤ m + dl + 1) :
    t ≤ m + dl + 1 ∧ m + dl ≤ t + dl := ⟨h2, by omega⟩

private theorem dl_min_add_case (m t dl : Nat) : (if m < t then m else t) + dl =
      (if m + dl < t + dl then m + dl else t + dl) := by
  split_ifs <;> omega

private theorem dl_learnOf_at
    (codec : Codec.Bytes Message)
    (st : State) (d : NodeID) (e : Nat)
    (c : ViewProof) : learnOf codec st (d, e, c) =
      if HonestAt st.nodes d ∧
        (learnCreated codec st.sched.pendingm d e c).card > 0 then
        some (Set_.min_ (learnCreated codec st.sched.pendingm d e c) +
            st.sched.delay)
      else none := rfl

theorem learn_next_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (k : NodeID × Nat × ViewProof)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                         | .global _ => False)
    (h4 : match tr with
      | .local_ dest _ _ =>
        dest < (aState codec cparams st).nodes.length ∧
          (aState codec cparams st).nodes[dest]!.isSome = true
      | .global _ => False) :
    let st' := nextSt crypto addr codec st tr
    let r := AbstractCoreReq.learnAt (privateCall crypto codec) crypto codec
      (aState codec cparams st) (aTrans crypto addr codec cparams st tr) k
    (Dafny.IMap.Mem (learnOf codec st') k ↔ r.isSome = true) ∧
    (∀ h : Dafny.IMap.Mem (learnOf codec st') k,
      Dafny.IMap.get (learnOf codec st') k h = r.get!) := by
  intro st' r
  apply dl_opt_mem_get
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  obtain ⟨d, ep, c⟩ := k
  simp only at h3
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have habs := dl_aTrans_abs (addr := addr) crypto codec cparams st (.local_ dest ctx l)
  have hH := dl_honest_next (.local_ dest ctx l) h2
  have hI := invar_next crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2
  simp only at hI
  have hN := dl_net_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.dir
  simp only at hN
  have hPS := pending_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.dir
  simp only at hPS
  have hlearn : (aState codec cparams st).extra.learn = learnOf codec st := rfl
  simp only [r, AbstractCoreReq.learnAt]
  rw [habs, Dafny.IMap.dite_mem_get, hlearn]
  simp only [st'] at *
  generalize hS' : nextSt crypto addr codec st (.local_ dest ctx l) = S' at *
  have htime : S'.sched.time = st.sched.time := by
    rw [hN.2.1, ite_eq_right (fun h => by cases h.1)]
  have hdel : S'.sched.delay = st.sched.delay := hPS.1
  by_cases hd : HonestAt st.nodes d
  swap
  · rw [dl_learnOf_at, ite_eq_right (fun h => hd ((hH d).1 h.1))]
    have : ¬ (d < (aState codec cparams st).nodes.length ∧
        (aState codec cparams st).nodes[d]!.isSome = true) := by
      rw [mc_a_nodes_length, mc_a_nodes_getElem!]
      rintro ⟨h1, h2⟩
      exact hd ⟨h1, by rwa [Option.isSome_map] at h2⟩
    rw [honestNode_iff_guard, ite_eq_left this]
  have hdA : d < (aState codec cparams st).nodes.length ∧
      (aState codec cparams st).nodes[d]!.isSome = true := by
    rw [mc_a_nodes_length, mc_a_nodes_getElem!]
    exact ⟨hd.1, by rw [Option.isSome_map]; exact hd.2⟩
  rw [honestNode_iff_guard, ite_eq_right (not_not.mpr hdA)]
  have hd' : HonestAt S'.nodes d := (hH d).2 hd
  have hT : (aState codec cparams st).time = st.sched.time := rfl
  have hDl : (aState codec cparams st).delay = st.sched.delay := rfl
  have hSt : (aState codec cparams st).stable = st.sched.stable := rfl
  have hInv' := hI.1
  simp only [hb]
  have hDV : learnOf codec S' (d, ep, c) =
      (if h : Dafny.IMap.Mem (learnOf codec S') (d, ep, c) then
        if (aState codec cparams st).time ≤ Dafny.IMap.get (learnOf codec S')
            (d, ep, c) h + 1 ∧ Dafny.IMap.get (learnOf codec S') (d, ep, c) h ≤
              (aState codec cparams st).time +
                (aState codec cparams st).delay then
          some (Dafny.IMap.get (learnOf codec S') (d, ep, c) h)
        else none
      else none) := by
    by_cases hc : (learnCreated codec S'.sched.pendingm d ep c).card > 0
    · have hv : learnOf codec S' (d, ep, c) =
          some (Set_.min_ (learnCreated codec S'.sched.pendingm d ep c) +
              S'.sched.delay) := by
        rw [dl_learnOf_at, ite_eq_left ⟨hd', hc⟩]
      simp only [Dafny.IMap.Mem, Dafny.IMap.get, hv, Option.isSome_some,
        Option.get_some, ↓reduceDIte]
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
      have hm := (Set_.min_le_and_mem _ x hx).2
      obtain ⟨e, he, hed, -, hec⟩ := (learnCreated_in codec _ d ep c _).1 hm
      have h1' := hInv'.net.created e he
      have h2' := hInv'.pend.fresh e ⟨he, by rw [hed]; exact hd'.1⟩
      rw [htime, hdel, hec] at h2'
      rw [htime, hec] at h1'
      rw [ite_eq_left (by rw [hT, hDl, hdel]; exact dl_win _ _ _ h1' h2')]
    · have hv : learnOf codec S' (d, ep, c) = none := by
        rw [dl_learnOf_at, ite_eq_right (fun h => hc h.2)]
      simp only [Dafny.IMap.Mem, hv, Option.isSome_none,
          Bool.false_eq_true, ↓reduceDIte]
  have hND : ¬ (∃ cr s msg p, l = .message cr s msg p ∧ dest = d ∧
        AbstractCoreReq.epochCertOf codec msg = some (ep, c)) →
      learnOf codec S' (d, ep, c) =
        (if (aState codec cparams st).stable = true ∧
            AbstractCoreReq.Gossips (privateCall crypto codec) crypto codec
              (aState codec cparams st)
                (aTrans crypto addr codec cparams st (.local_ dest ctx l)) ep c
          then some (if (learnOf codec st (d, ep, c)).isSome = true ∧
              (learnOf codec st (d, ep, c)).get! <
                (aState codec cparams st).time +
                  (aState codec cparams st).delay then
              (learnOf codec st (d, ep, c)).get!
            else (aState codec cparams st).time +
                  (aState codec cparams st).delay)
          else learnOf codec st (d, ep, c)) := by
    intro hdv
    have hokS :
        AbstractCoreReq.Gossips (privateCall crypto codec) crypto codec
        (aState codec cparams st)
          (aTrans crypto addr codec cparams st (.local_ dest ctx l)) ep c →
        EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
          Transition Nonce) := by
      intro hg
      cases l with
      | timeout t =>
        refine ⟨h3.1, h3.2, ?_⟩
        simp
          only [AbstractCoreReq.Gossips, hb, AbstractCoreReq.TicksDue,
          not_true_eq_false, false_and, false_or] at hg
        exact hg.2.2.1.2.1
      | interrupt => exact ⟨h3.1, h3.2, trivial⟩
      | message c s m p => exact ⟨h3.1, h3.2, trivial⟩
    have hokA : ∀ hok :
        EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
        Transition Nonce),
        (AbstractCoreReq.Gossips (privateCall crypto codec) crypto codec
          (aState codec cparams st)
            (aTrans crypto addr codec cparams st (.local_ dest ctx l)) ep c ↔
          (StepGossips crypto codec st (.local_ dest ctx l) ∧
            ep = (stepHandle crypto codec st (.local_ dest ctx l)).1.epoch ∧
            c = (stepHandle crypto codec st (.local_ dest ctx l)).1.ecert)) ∧
        (∀ tx, tx ∈ (stepHandle crypto codec st (.local_ dest ctx l)).2 ∧
          (AbstractCoreReq.epochCertOf codec tx.msg).isSome = true →
          StepGossips crypto codec st (.local_ dest ctx l) ∧
          AbstractCoreReq.epochCertOf codec tx.msg =
            some ((stepHandle crypto codec st (.local_ dest ctx l)).1.epoch,
              (stepHandle crypto codec st (.local_ dest ctx l)).1.ecert)) ∧
        (StepGossips crypto codec st (.local_ dest ctx l) → ∀ d' : Nat,
          d' < st.nodes.length →
          ({ dest := d', msg := gossipMsg codec
              (stepHandle crypto codec st (.local_ dest ctx l)).1,
             sigs := [] } : Tx) ∈
            (stepHandle crypto codec st (.local_ dest ctx l)).2) ∧
        AbstractCoreReq.epochCertOf codec
            (gossipMsg codec
                (stepHandle crypto codec st (.local_ dest ctx l)).1) =
          some ((stepHandle crypto codec st (.local_ dest ctx l)).1.epoch,
            (stepHandle crypto codec st (.local_ dest ctx l)).1.ecert) := by
      intro hok
      have hSA := step_abstract crypto (addr := addr) codec cparams st (.local_ dest ctx l)
          h2 ⟨trivial, hok⟩
      have hTF := step_txs_forms crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1
          h2 ⟨trivial, hok⟩
      simp only at hSA hTF
      exact ⟨hSA.2.2 ep c, hTF.1, hTF.2.1, hTF.2.2⟩
    have hsub : ∀ x, x ∈ learnCreated codec st.sched.pendingm d ep c →
        x ∈ learnCreated codec S'.sched.pendingm d ep c := by
      intro x hx
      obtain ⟨e, he, hed, hek, hec⟩ := (learnCreated_in codec _ d ep c x).1 hx
      refine (learnCreated_in codec _ d ep c x).2
          ⟨e, hPS.2.1 e ⟨he, ?_⟩, hed, hek, hec⟩
      rintro ⟨hm, rfl⟩
      cases l with
      | message cr s m p => exact hdv ⟨cr, s, m, p, rfl, hed, hek⟩
      | _ => exact hm.elim
    have hsup : ∀ x, x ∈ learnCreated codec S'.sched.pendingm d ep c →
        x ∈ learnCreated codec st.sched.pendingm d ep c ∨
          ((aState codec cparams st).stable = true ∧
            AbstractCoreReq.Gossips (privateCall crypto codec) crypto codec
              (aState codec cparams st)
                (aTrans crypto addr codec cparams st (.local_ dest ctx l)) ep c ∧
            x = st.sched.time) := by
      intro x hx
      obtain ⟨e, he, hed, hek, hec⟩ := (learnCreated_in codec _ d ep c x).1 hx
      by_cases hin : e ∈ st.sched.pendingm
      · exact Or.inl
            ((learnCreated_in codec _ d ep c x).2 ⟨e, hin, hed, hek, hec⟩)
      · right
        have hok :
            EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
            Transition Nonce) := by
          by_contra hnok
          exact hin (hPS.2.2.2.1 (fun h => hnok h.2) he)
        obtain ⟨hst, tx, htx, rfl⟩ := hPS.2.2.2.2.1 hok e ⟨he, hin⟩
        simp only at hed hek hec
        obtain ⟨hsg, hepc⟩ := (hokA hok).2.1 tx ⟨htx, by rw [hek]; rfl⟩
        rw [hek] at hepc
        simp only [Option.some.injEq, Prod.mk.injEq] at hepc
        exact ⟨hSt ▸ hst, (hokA hok).1.2 ⟨hsg, hepc.1, hepc.2⟩, hec.symm⟩
    have hnew : (aState codec cparams st).stable = true ∧
        AbstractCoreReq.Gossips (privateCall crypto codec) crypto codec
          (aState codec cparams st)
            (aTrans crypto addr codec cparams st (.local_ dest ctx l)) ep c →
        st.sched.time ∈ learnCreated codec S'.sched.pendingm d ep c := by
      rintro ⟨hst, hg⟩
      have hok := hokS hg
      obtain ⟨hsg, he1, hc1⟩ := (hokA hok).1.1 hg
      have htx := (hokA hok).2.2.1 hsg d hd.1
      have hev := hPS.2.2.2.2.2.1 ⟨hok, hSt ▸ hst⟩ _ htx
      refine (learnCreated_in codec _ d ep c _).2 ⟨_, hev, rfl, ?_, rfl⟩
      simp only
      rw [(hokA hok).2.2.2, he1, hc1]
    by_cases hs : (aState codec cparams st).stable = true ∧
        AbstractCoreReq.Gossips (privateCall crypto codec) crypto codec
          (aState codec cparams st)
            (aTrans crypto addr codec cparams st (.local_ dest ctx l)) ep c
    · rw [ite_eq_left hs]
      have hC : learnCreated codec S'.sched.pendingm d ep c =
          learnCreated codec st.sched.pendingm d ep c ∪ {st.sched.time} := by
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro hx
          rcases hsup x hx with h | h
          · exact Or.inl h
          · exact Or.inr h.2.2
        · rintro (h | rfl)
          · exact hsub x h
          · exact hnew hs
      have hcard : (learnCreated codec S'.sched.pendingm d ep c).card > 0 :=
        Finset.card_pos.mpr ⟨_, hnew hs⟩
      rw [dl_learnOf_at, ite_eq_left ⟨hd', hcard⟩, dl_learnOf_at,
          min_add_ _ _ _ hC, hdel, hT, hDl]
      by_cases hc0 : (learnCreated codec st.sched.pendingm d ep c).card > 0
      · simp only [hd, hc0, true_and, ↓reduceIte, Option.isSome_some,
            Option.get!_some]
        exact congrArg some (dl_min_add_case _ _ _)
      · simp only [hd, hc0, true_and, false_and, ↓reduceIte, Option.isSome_none,
          Bool.false_eq_true]
    · rw [ite_eq_right hs]
      have hC : learnCreated codec S'.sched.pendingm d ep c =
          learnCreated codec st.sched.pendingm d ep c := by
        ext x
        constructor
        · intro hx
          rcases hsup x hx with h | h
          · exact h
          · exact (hs ⟨h.1, h.2.1⟩).elim
        · exact hsub x
      rw [dl_learnOf_at, dl_learnOf_at, hC, hdel]
      simp only [hd, hd', true_and]
  generalize hev : EnumeratedNetwork.transitionEvent crypto
    (.local_ dest ctx l : Transition Nonce) = evt
  rcases evt with _ | _ | ⟨msg, sigs⟩
  · simp only [and_false, ↓reduceIte]
    refine hND ?_
    rintro ⟨cr, s, m, p, rfl, -⟩; simp [EnumeratedNetwork.transitionEvent] at hev
  · simp only [and_false, ↓reduceIte]
    refine hND ?_
    rintro ⟨cr, s, m, p, rfl, -⟩; simp [EnumeratedNetwork.transitionEvent] at hev
  · have hl : ∃ cr s p, l = .message cr s msg p := by
      cases l with
      | message cr s m p =>
        simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at hev
        exact ⟨cr, s, p, by rw [hev.1]⟩
      | _ => simp [EnumeratedNetwork.transitionEvent] at hev
    obtain ⟨cr, s, p, rfl⟩ := hl
    by_cases hc : dest = d ∧
        (privateCall crypto codec).epochcert msg = some (ep, c)
    · simp only [hc, and_self, ↓reduceIte]
      exact hDV
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      refine hND ?_
      rintro ⟨cr', s', m', p', he, h1, h2⟩
      cases he
      exact hc ⟨h1, h2⟩

private theorem dl_i_map_of_pred {K V : Type} (m : K → Option V) (P : K → Prop)
    [DecidablePred P] (f : K → V) (h1 : ∀ k, Dafny.IMap.Mem m k ↔ P k)
    (h2 : ∀ k (h : Dafny.IMap.Mem m k), Dafny.IMap.get m k h = f k) :
    m = Dafny.IMap.ofPred P f := by
  funext k
  unfold Dafny.IMap.ofPred
  by_cases hk : P k
  · rw [ite_eq_left hk, Dafny.IMap.get_eq m k ((h1 k).2 hk), h2]
  · rw [ite_eq_right hk]
    have : ¬ Dafny.IMap.Mem m k := fun h => hk ((h1 k).1 h)
    unfold Dafny.IMap.Mem at this
    cases hc : m k <;> simp_all

private theorem dl_deadlines_same
    (codec : Codec.Bytes Message)
    (st st' : State)
    (hH : ∀ i, HonestAt st'.nodes i ↔ HonestAt st.nodes i)
    (hdel : st'.sched.delay = st.sched.delay)
    (hp : ∀ e, HonestAt st.nodes e.dest →
        (e ∈ st'.sched.pendingm ↔ e ∈ st.sched.pendingm)) :
    learnOf codec st' = learnOf codec st := by
  have hLC : ∀ d ep c, HonestAt st.nodes d →
      learnCreated codec st'.sched.pendingm d ep c =
        learnCreated codec st.sched.pendingm d ep c := by
    intro d ep c hd
    ext x
    rw [learnCreated_in, learnCreated_in]
    constructor
    · rintro ⟨e, he, h1, h2⟩; exact ⟨e, (hp e (h1 ▸ hd)).1 he, h1, h2⟩
    · rintro ⟨e, he, h1, h2⟩; exact ⟨e, (hp e (h1 ▸ hd)).2 he, h1, h2⟩
  funext k
  unfold learnOf Dafny.IMap.ofPred
  by_cases hk : HonestAt st.nodes k.1
  · simp only [hH, hk, hLC k.1 k.2.1 k.2.2 hk, hdel, true_and]
  · simp only [hH, hk, false_and, ↓reduceIte]

theorem deadlines_stay {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (h1 : Invar crypto addr codec cparams st)
    (h2 :
        ¬ (match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                          | .global _ => False)) :
    let st' := nextSt crypto addr codec st tr
    learnOf codec st' = learnOf codec st := by
  dsimp only
  have hH := dl_honest_next tr h1
  have hsh := nextState_shape crypto (addr := addr) codec st tr h1.dir
  have hh := schedHandle_facts st.sched tr
  have hP : (nextSt crypto addr codec st tr).sched.delay = st.sched.delay ∧
      (∀ e, HonestAt st.nodes e.dest →
        (e ∈ (nextSt crypto addr codec st tr).sched.pendingm ↔
            e ∈ st.sched.pendingm)) := by
    rcases tr with g | ⟨dest, ctx, l⟩
    · simp only at hsh
      have hs2 : (nextSt crypto addr codec st (.global g)).sched.delay =
          st.sched.delay ∧ (nextSt crypto addr codec st (.global g)).sched.pendingm =
            st.sched.pendingm := by
        split at hsh <;> rw [hsh.2] <;> (try cases g) <;> exact ⟨rfl, rfl⟩
      exact ⟨hs2.1, fun e _ => by rw [hs2.2]⟩
    · simp only at hsh hh h2
      have hok :
          ¬ EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
          Transition Nonce) := fun h => h2 ⟨h.1, h.2.1⟩
      rw [ite_eq_right hok] at hsh
      rw [hsh.2]
      cases l with
      | message c s m p =>
        refine ⟨hh.2.2.1, fun e he => ?_⟩
        simp only
        rw [hh.2.2.2.2.2.1]
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · intro h; refine ⟨h, fun hr => h2 ?_⟩; rw [hr] at he; exact he
      | timeout t =>
        exact ⟨hh.2.2.1, fun e _ => by simp only; rw [hh.2.2.2.2.2.2.1]⟩
      | interrupt => exact ⟨rfl, fun e _ => Iff.rfl⟩
  exact dl_deadlines_same codec st (nextSt crypto addr codec st tr) hH hP.1 hP.2

private theorem dl_aNext_extra {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (ast : AbstractCoreReq.State)
    (atr : AbstractCoreReq.Transition Nonce) :
    (aNext crypto codec ast atr).extra =
      AbstractCoreReq.nextBase (privateCall crypto codec) crypto
        codec ast atr := by
  unfold aNext ProofBuilder.next
  rcases atr with ⟨b, ab⟩
  rcases b with g | ⟨dest, ctx, l⟩
  · cases g
    · simp [AbstractCoreReq.nextBase]
    · simp only [AbstractCoreReq.nextBase]; simp; split <;> rfl
    · simp [AbstractCoreReq.nextBase]
  · simp

theorem extra_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    (aState codec cparams st').extra =
      (aNext crypto codec (aState codec cparams st)
          (aTrans crypto addr codec cparams st tr)).extra := by
  intro st'
  rw [dl_aNext_extra]
  have hX : ∀ s, (aState codec cparams s).extra =
      interpretExtra codec cparams s := fun _ => rfl
  rw [hX]
  have hI := invar_next crypto (addr := addr) codec cparams st tr h2
  have hCl := clocks_next crypto (addr := addr) codec cparams st tr h2
  have hsh := nextState_shape crypto (addr := addr) codec st tr h2.dir
  simp only at hI hCl hsh
  have hstay : st'.nodes = st.nodes → clocksOf st' = clocksOf st →
      learnOf codec st' = learnOf codec st →
      interpretExtra codec cparams st' = (aState codec cparams st).extra := by
    intro hn hc hd
    rw [hX]
    simp only [interpretExtra, hn, hc, hd]
  rcases tr with g | ⟨dest, ctx, l⟩
  · dsimp only at hsh hCl
    have hNB :
        AbstractCoreReq.nextBase (privateCall crypto codec) crypto codec
        (aState codec cparams st) (aTrans crypto addr codec cparams st (.global g)) =
        (aState codec cparams st).extra := by
      have : ∃ g', (aTrans crypto addr codec cparams st (.global g)).base =
          .global g' := by
        simp only [aTrans, NetworkAbstraction.filterTransition]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨g', hg⟩ := this
      simp only [AbstractCoreReq.nextBase, hg]
    rw [hNB]
    have hsc : st'.nodes = st.nodes := by
      by_cases hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.global g :
          Transition Nonce)
      · rw [ite_eq_left hok] at hsh
        exact hsh.1
      · rw [ite_eq_right hok] at hsh
        exact hsh.1
    have hCl' : clocksOf st' = clocksOf st := by simpa using hCl
    exact hstay hsc hCl'
        (deadlines_stay crypto (addr := addr) codec cparams st _ h2 (fun h => h))
  · dsimp only at hsh hCl
    have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
    have hA := a_nodeAt codec cparams st dest
    by_cases hd : HonestAt st.nodes dest
    · have hdA : dest < (aState codec cparams st).nodes.length ∧
          (aState codec cparams st).nodes[dest]!.isSome = true :=
        ⟨by rw [hA.1]; exact hd.1, by rw [hA.2.1 hd.1]; exact hd.2⟩
      simp only [AbstractCoreReq.nextBase, hb]
      rw [honestNode_iff_guard, ite_eq_right (not_not.mpr hdA)]
      have hCl' : clocksOf st' = AbstractCoreReq.nextClocks
          (aState codec cparams st)
          (aTrans crypto addr codec cparams st (.local_ dest ctx l)) := by
            simpa [hd] using hCl
      have hL : learnOf codec st' =
          AbstractCoreReq.nextLearn (privateCall crypto codec)
          crypto codec (aState codec cparams st)
            (aTrans crypto addr codec cparams st (.local_ dest ctx l)) :=
        dl_i_map_of_pred _ _ _
          (fun k => (learn_next_at crypto (addr := addr) codec cparams st _ k h1 h2 hd hdA).1)
          (fun k => (learn_next_at crypto (addr := addr) codec cparams st _ k h1 h2 hd hdA).2)
      have hP : interpretParams st'.nodes =
          (aState codec cparams st).extra.params := hI.2.2.2.2.2
      simp only [interpretExtra, hCl', hL, hP]
    · have hNB :
          AbstractCoreReq.nextBase (privateCall crypto codec) crypto codec
          (aState codec cparams st)
            (aTrans crypto addr codec cparams st (.local_ dest ctx l)) =
          (aState codec cparams st).extra := by
        simp only [AbstractCoreReq.nextBase, hb]
        rw [honestNode_iff_guard, ite_eq_left]
        rintro ⟨h1, h2⟩
        rw [hA.1] at h1
        exact hd ⟨h1, by rw [← hA.2.1 h1]; exact h2⟩
      rw [hNB]
      have hok :
          ¬ EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
          Transition Nonce) := fun h => hd ⟨h.1, h.2.1⟩
      rw [ite_eq_right hok] at hsh
      have hCl' : clocksOf st' = clocksOf st := by simpa [hd] using hCl
      exact hstay hsh.1 hCl' (deadlines_stay crypto (addr := addr) codec cparams st _ h2 hd)

end CoreReqRemoveNetwork
