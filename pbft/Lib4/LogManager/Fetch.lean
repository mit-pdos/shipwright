import Lib4.LogManager.Heartbeat
import Lib4.LogManager.FetchStep

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LMFetch

open AbstractLogManager

variable {Private Nonce : Type}

theorem tickFacts_of (st : State Private) (asker holder : NodeID) (num : SeqNum)
    (hA : FetchActive st asker holder) (ht : TickOk st) :
    TickFacts st asker holder num := by
  obtain ⟨hs, ⟨a, ha⟩, ⟨hn, hh⟩⟩ := hA
  obtain ⟨hc, hd1, hd2, hd3, hd4⟩ := ht hs
  have hclk : ∀ i n, HonestNode st.nodes i n → st.time ≤ clockOf st i + st.delay := by
    intro i n hi
    obtain ⟨hm, hle⟩ := hc i n hi
    unfold clockOf
    rw [dif_pos hm]; exact hle
  refine ⟨fun L T hT => ?_, fun T hT => ?_, fun T hT => ?_, hclk asker a ha, hclk holder hn hh⟩
  · have hm : Dafny.IMap.Mem st.extra.stablereach (asker, L) := by
      unfold Dafny.IMap.Mem; rw [hT]; rfl
    have := hd4 _ hm
    unfold Dafny.IMap.get at this
    rw [show (st.extra.stablereach (asker, L)).get hm = T by simp [hT]] at this
    exact this
  · have hm : Dafny.IMap.Mem st.extra.fetchreach (asker, holder, num) := by
      unfold Dafny.IMap.Mem; unfold frOf at hT; rw [hT]; rfl
    have := hd2 _ hm
    unfold Dafny.IMap.get at this
    unfold frOf at hT
    rw [show (st.extra.fetchreach (asker, holder, num)).get hm = T by simp [hT]] at this
    exact this
  · unfold drOf at hT
    split_ifs at hT
    have hm : Dafny.IMap.Mem st.extra.decreach
        (asker, num, (nodeOf st holder).fetched.get! num) := by
      unfold Dafny.IMap.Mem; rw [hT]; rfl
    have := hd3 _ hm
    unfold Dafny.IMap.get at this
    rw [show (st.extra.decreach (asker, num, (nodeOf st holder).fetched.get! num)).get hm
      = T by simp [hT]] at this
    exact this

theorem next_dead (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (dest : NodeID)
    (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition Private) (hd : ¬ ∃ n, HonestNode st.nodes dest n) :
    nextS pcall crypto codec st { base := .local_ dest ctx l, abs := abs } = st := by
  obtain ⟨sst, sdl, stm, sex, snd⟩ := st
  simp only [nextS, ProofBuilder.next]
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  congr 1
  · simp only [nextBase] at hd ⊢
    rw [if_pos hd]
  · apply List.ext_getElem
    · simp [ProofBuilder.nextNodes]
    · intro i h1 h2
      simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
      rcases hsn : snd[i] with _ | n
      · rfl
      · have hi : i ≠ dest := by
          rintro rfl
          apply hd
          refine ⟨n, ?_⟩
          unfold HonestNode
          simp only [List.getElem?_eq_getElem h2, hsn]
        simp only [Option.some.injEq, nextNode, hi, ↓reduceIte]

theorem active_next (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (tr : Transition Private Nonce)
    (asker holder : NodeID) (hA : FetchActive st asker holder) :
    FetchActive (nextS pcall crypto codec st tr) asker holder := by
  obtain ⟨hs, ⟨a, ha⟩, ⟨hn, hh⟩⟩ := hA
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    simp only [nextS, ProofBuilder.next]
    split_ifs
    · exact ⟨hs, ⟨a, ha⟩, ⟨hn, hh⟩⟩
    · cases g
      · exact ⟨rfl, ⟨a, ha⟩, ⟨hn, hh⟩⟩
      · exact ⟨hs, ⟨a, ha⟩, ⟨hn, hh⟩⟩
      · exact ⟨hs, ⟨a, ha⟩, ⟨hn, hh⟩⟩
  | local_ dest ctx l =>
    obtain ⟨-, -, hs', -, hnodes⟩ := next_local pcall crypto codec st dest ctx l abs
    exact ⟨by rw [hs']; exact hs, ⟨_, hnodes asker a ha⟩, ⟨_, hnodes holder hn hh⟩⟩

theorem fetch_task_spec (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (tr : Transition Private Nonce)
    (asker holder : NodeID) (num : SeqNum)
    (rd : Readings pcall codec st.extra.priv)
    (hle : ∀ id (h : id ∈ st.extra.clocks), st.extra.clocks.get id h ≤ st.time)
    (htk : tr.base = .global .tick → TickOk st)
    (hen : FetchEnabled st tr asker holder num)
    (hnf : ¬ FetchFair pcall crypto asker holder num st tr) :
    FetchActive st asker holder ∧
    (less (fkey (nextS pcall crypto codec st tr) asker holder num) (fkey st asker holder num) ∨
      (fkey (nextS pcall crypto codec st tr) asker holder num = fkey st asker holder num ∧
        tr.base ≠ .global .tick)) := by
  have hA : FetchActive st asker holder := by
    obtain ⟨a, hn, ha, hh, -, -, hs⟩ := hen
    exact ⟨hs, ⟨a, ha⟩, ⟨hn, hh⟩⟩
  refine ⟨hA, ?_⟩
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    cases g with
    | stabilize =>
      right
      refine ⟨?_, by simp⟩
      simp only [nextS, ProofBuilder.next]
      rfl
    | noop =>
      right
      refine ⟨?_, by simp⟩
      simp only [nextS, ProofBuilder.next]
      split_ifs <;> rfl
    | tick =>
      left
      have ht := htk rfl
      have e : nextS pcall crypto codec st { base := .global .tick, abs := abs } =
          { st with time := st.time + 1 } := by
        simp only [nextS, ProofBuilder.next]
        rw [if_neg (by simp [ht])]
        rfl
      rw [e]
      exact fkey_tick_lt st asker holder num (tickFacts_of st asker holder num hA ht)
  | local_ dest ctx l =>
    by_cases hlive : ∃ n, HonestNode st.nodes dest n
    · have hS := stepFacts pcall crypto codec st dest ctx l abs asker holder num rd hle hlive
        hen hnf
      rcases measure_local_le _ _ asker holder num _ hS with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, by simp⟩
    · right
      rw [next_dead pcall crypto codec st dest ctx l abs hlive]
      exact ⟨rfl, by simp⟩

theorem next_time (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (tr : Transition Private Nonce) :
    (nextS pcall crypto codec st tr).time =
      if tr.base = .global .tick ∧ TickOk st then st.time + 1 else st.time := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    cases g <;> simp only [nextS, ProofBuilder.next] <;> split_ifs <;> simp_all
  | local_ d c l => simp [nextS, ProofBuilder.next]

theorem fkey_congr {s1 s2 : State Private} (asker holder : NodeID) (num : SeqNum)
    (ht : s1.time = s2.time) (hd : s1.delay = s2.delay) (he : s1.extra = s2.extra)
    (hn : s1.nodes = s2.nodes) : fkey s1 asker holder num = fkey s2 asker holder num := by
  obtain ⟨_, _, _, _, _⟩ := s1
  obtain ⟨_, _, _, _, _⟩ := s2
  simp only at ht hd he hn
  subst ht hd he hn
  rfl

end LMFetch

namespace LogManagerRemoveNetwork

open LMFetch

theorem privateCall_readings {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : Private) :
    Readings (privateCall crypto codec) codec priv := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun msg sigs h => ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨voter, craw, -, -, hm, -⟩ := mc_ckVote_shape crypto codec priv msg sigs v hv
  exact ⟨voter, craw, hm⟩

theorem aState_clocks_le {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message) (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (hinv : InvarHelper crypto addr codec cparams st) :
    ∀ id (h : id ∈ (aState crypto codec cparams st).extra.clocks),
      (aState crypto codec cparams st).extra.clocks.get id h ≤
        (aState crypto codec cparams st).time := by
  intro id h
  have hm : id ∈ clocksOf st := h
  have hm' := hm
  simp only [clocksOf, Dafny.Map.mem_filter, decide_eq_true_eq] at hm'
  have hgv : (clocksOf st).get id hm = st.sched.donet.get! id := by
    rw [Dafny.Map.get_eq_get!]
    simp only [Dafny.Map.get!, clocksOf, Dafny.Map.get?_filter, decide_eq_true_eq]
    simp only [hm'.2, ↓reduceIte]
  show (clocksOf st).get id hm ≤ st.sched.time
  rw [hgv]
  exact hinv.net.1 id hm'.1

theorem fetch_task {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message) (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (asker holder : NodeID) (num : SeqNum) (hc : Codec.Invertible codec)
    (hinv : InvarHelper crypto addr codec cparams st)
    (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir
      (crypto.directory addr) cparams)
    (hen : AbstractLogManager.FetchEnabled (aState crypto codec cparams st)
      (aTrans crypto addr codec cparams st tr) asker holder num)
    (hnf : ¬ AbstractLogManager.FetchFair (privateCall crypto codec) crypto
      asker holder num (aState crypto codec cparams st)
      (aTrans crypto addr codec cparams st tr)) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := fetchMeasure (aState crypto codec cparams st) asker holder num
    let (amu', ctask') := fetchMeasure (aState crypto codec cparams st') asker holder num
    Orders.NatNat amu' amu ∨
      (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  intro st'
  simp only [st']
  clear st'
  set A := aState crypto codec cparams st with hAdef
  set R := aTrans crypto addr codec cparams st tr with hRdef
  have hTk : EnumeratedNetwork.TickOk st.sched st.nodes.length → AbstractLogManager.TickOk A :=
    fun h => (state_ok crypto (addr := addr) codec cparams st h1 hD).1 ⟨hinv, h⟩
  have htk : R.base = .global .tick → AbstractLogManager.TickOk A := by
    intro hb
    apply hTk
    simp only [hRdef, aTrans, NetworkAbstraction.filterTransition] at hb
    split_ifs at hb with hf
    · cases hb
    · rcases tr with g | ⟨d, c, l⟩
      · cases hb
        by_contra hn
        exact hf ⟨hn, rfl⟩
      · cases hb
  obtain ⟨hA, hstep⟩ := fetch_task_spec (privateCall crypto codec) crypto codec A R asker holder
    num (privateCall_readings crypto codec _) (aState_clocks_le crypto codec cparams st hinv)
    htk hen hnf
  set N := aNext crypto codec A R with hN
  have hx := extra_next crypto (addr := addr) codec cparams st tr hc hinv
  have hn := nodes_next crypto (addr := addr) codec cparams st tr hinv
  obtain ⟨hstab', htime', -, -, -⟩ := dl_net_step crypto (addr := addr) codec st tr hinv.dir
  have hdl := (pending_step crypto (addr := addr) codec st tr hinv.dir).1
  have htmN : (aState crypto codec cparams (nextSt crypto addr codec st tr)).time = N.time := by
    show (nextSt crypto addr codec st tr).sched.time = N.time
    rw [htime', hN, aNext, ← nextS, next_time]
    have hAt : A.time = st.sched.time := rfl
    rw [hAt]
    by_cases hT : tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length
    · have hb : R.base = .global .tick := by
        simp only [hRdef, aTrans, NetworkAbstraction.filterTransition]
        rw [if_neg (fun h => h.1 hT.2), hT.1]
      rw [if_pos hT, if_pos ⟨hb, hTk hT.2⟩]
    · rw [if_neg hT, if_neg]
      rintro ⟨hb, -⟩
      simp only [hRdef, aTrans, NetworkAbstraction.filterTransition] at hb
      split_ifs at hb with hf
      · cases hb
      · exact hT ⟨hb, Classical.byContradiction fun hn => hf ⟨hn, hb⟩⟩
  have hdN : (aState crypto codec cparams (nextSt crypto addr codec st tr)).delay = N.delay := by
    show (nextSt crypto addr codec st tr).sched.delay = N.delay
    rw [hdl]
    simp only [hN, aNext, ProofBuilder.next]
    split_ifs
    · rfl
    · split <;> (try split) <;> rfl
  have hk : fkey (aState crypto codec cparams (nextSt crypto addr codec st tr)) asker holder num =
      fkey N asker holder num := fkey_congr asker holder num htmN hdN hx hn
  have hA' : FetchActive (aState crypto codec cparams (nextSt crypto addr codec st tr))
      asker holder := by
    have hAN := active_next (privateCall crypto codec) crypto codec A R asker holder hA
    obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hAN
    refine ⟨hstab' hA.1, ⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · show HonestNode (aState crypto codec cparams (nextSt crypto addr codec st tr)).nodes asker a
      rw [hn]; exact ha
    · show HonestNode (aState crypto codec cparams (nextSt crypto addr codec st tr)).nodes holder b
      rw [hn]; exact hb
  rw [fetchMeasure_active _ _ _ _ hA, fetchMeasure_active _ _ _ _ hA', hk]
  rcases hstep with h | ⟨h, hnt⟩
  · exact Or.inl h
  · right
    refine ⟨fun hf => ?_, h.symm, rfl⟩
    apply hnt
    obtain ⟨htr, hok⟩ := (CoreTimer.fair_tick st tr).1 hf
    subst htr
    simp only [hRdef, aTrans, NetworkAbstraction.filterTransition]
    rw [if_neg (fun h => h.1 hok)]

end LogManagerRemoveNetwork
