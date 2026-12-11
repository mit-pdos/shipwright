import Framework.Netaux.NetworkAbstraction
import Framework.Netaux.KeyedAbstractNetwork

open Runtime (PublicKey Time)

namespace RankView

section
variable (dir : Runtime.Members)

def rank (k : PublicKey) : Nat := (dir.rank? k).getD dir.size

def keyAt (i : Nat) : PublicKey := (dir.key? i).getD default

def rankEnvelope (e : Network.Envelope) : EnumeratedNetwork.Envelope :=
  { src := rank dir e.src, msg := e.msg }

def rankEvent (e : Network.MessageEvent) : EnumeratedNetwork.MessageEvent :=
  { created := e.created, dest := rank dir e.dest, src := rank dir e.src,
    msg := e.msg, sigs := e.sigs }

def rankDonet (donet : Dafny.Map PublicKey Time) : Dafny.Map Nat Time :=
  (Dafny.Map.ofFn dir.size (fun i => donet.get! (keyAt dir i))).filter
    (fun i => decide (keyAt dir i ∈ donet))

def rankSchedule (sched : Network.Schedule) : EnumeratedNetwork.Schedule :=
  { stable := sched.stable, delay := sched.delay, time := sched.time,
    signed := sched.signed.image (rankEnvelope dir),
    pendingm := sched.pendingm.image (rankEvent dir),
    donet := rankDonet dir sched.donet }

def rankState {N : Type} (st : Network.State N) : EnumeratedNetwork.State N :=
  { sched := rankSchedule dir st.sched, nodes := dir.ranked.map st.nodes }

def MentionsSched (sched : Network.Schedule) : Prop :=
  (∀ k, k ∈ sched.donet → k ∈ dir.keys) ∧
  (∀ e ∈ sched.signed, e.src ∈ dir.keys) ∧
  (∀ e ∈ sched.pendingm, e.dest ∈ dir.keys ∧ e.src ∈ dir.keys)

def Mentions {N : Type} (st : Network.State N) : Prop :=
  MentionsSched dir st.sched ∧
  (∀ k, k ∉ dir.keys → st.nodes k = none)

open Classical in
noncomputable def unrankTask : EnumeratedNetwork.Task → Network.Task
  | .stabilizeF => .stabilizeF
  | .tickF => .tickF
  | .timeoutF i => .timeoutF (keyAt dir i)
  | .messageF m =>
    if h : ∃ e : Network.MessageEvent, e.dest ∈ dir.keys ∧
        e.src ∈ dir.keys ∧ rankEvent dir e = m then
      .messageF (Classical.choose h)
    else .messageF default

end

section
variable {dir : Runtime.Members}

theorem rank?_of_mem {k : PublicKey} (h : k ∈ dir.keys) :
    dir.rank? k = some (rank dir k) := by
  have hm : k ∈ dir.ranked := Runtime.Members.mem_ranked.mpr h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  simp [rank, dir.rank?_getElem i hi]

theorem rank?_eq_none {k : PublicKey} (h : k ∉ dir.keys) :
    dir.rank? k = none := by
  unfold Runtime.Members.rank?
  rw [List.idxOf?_eq_none_iff]
  simpa using h

theorem rank_of_not_mem {k : PublicKey} (h : k ∉ dir.keys) :
    rank dir k = dir.size := by
  simp [rank, rank?_eq_none h]

theorem mem_of_rank? {k : PublicKey} {i : Nat} (h : dir.rank? k = some i) :
    k ∈ dir.keys := by
  by_contra hn
  rw [rank?_eq_none hn] at h
  cases h

theorem rank_of_rank? {k : PublicKey} {i : Nat} (h : dir.rank? k = some i) :
    rank dir k = i := by
  simp [rank, h]

theorem keyAt_rank {k : PublicKey} (h : k ∈ dir.keys) :
    keyAt dir (rank dir k) = k := by
  simp [keyAt, Runtime.Members.key?_rank? (rank?_of_mem h)]

theorem rank_lt {k : PublicKey} (h : k ∈ dir.keys) : rank dir k < dir.size := by
  have := Runtime.Members.key?_rank? (rank?_of_mem h)
  unfold Runtime.Members.key? at this
  have := (List.getElem?_eq_some_iff.mp this).1
  simpa using this

theorem key?_of_lt {i : Nat} (h : i < dir.size) :
    dir.key? i = some (keyAt dir i) := by
  unfold keyAt Runtime.Members.key?
  rw [List.getElem?_eq_getElem (by simpa using h)]
  rfl

theorem keyAt_mem {i : Nat} (h : i < dir.size) : keyAt dir i ∈ dir.keys :=
  mem_of_rank? (Runtime.Members.rank?_key? (key?_of_lt h))

theorem rank_keyAt {i : Nat} (h : i < dir.size) : rank dir (keyAt dir i) = i :=
  rank_of_rank? (Runtime.Members.rank?_key? (key?_of_lt h))

theorem rank_inj {k k' : PublicKey} (h : k ∈ dir.keys) (h' : k' ∈ dir.keys)
    (he : rank dir k = rank dir k') : k = k' := by
  rw [← keyAt_rank h, ← keyAt_rank h', he]

theorem rank_lt_iff {k : PublicKey} : rank dir k < dir.size ↔ k ∈ dir.keys := by
  refine ⟨fun hl => ?_, rank_lt⟩
  by_contra hn
  rw [rank_of_not_mem hn] at hl
  exact lt_irrefl _ hl

theorem getElem_ranked {i : Nat} (h : i < dir.ranked.length) :
    dir.ranked[i] = keyAt dir i := by
  simp [keyAt, Runtime.Members.key?, List.getElem?_eq_getElem h]

theorem rankDonet_get? (d : Dafny.Map PublicKey Time) (i : Nat) :
    (rankDonet dir d).get? i =
      if i < dir.size ∧ keyAt dir i ∈ d then some (d.get! (keyAt dir i))
      else none := by
  unfold rankDonet
  rw [Dafny.Map.get?_filter, Dafny.Map.get?_ofFn]
  by_cases h1 : i < dir.size <;> by_cases h2 : keyAt dir i ∈ d <;> simp [h1, h2]

theorem mem_rankDonet (d : Dafny.Map PublicKey Time) (i : Nat) :
    i ∈ rankDonet dir d ↔ i < dir.size ∧ keyAt dir i ∈ d := by
  rw [Dafny.Map.mem_iff_get?_isSome, rankDonet_get?]
  split <;> simp_all

theorem rankDonet_get! (d : Dafny.Map PublicKey Time) {i : Nat}
    (h : i < dir.size) : (rankDonet dir d).get! i = d.get! (keyAt dir i) := by
  unfold Dafny.Map.get!
  rw [rankDonet_get?]
  by_cases h2 : keyAt dir i ∈ d
  · simp [h, h2]; rfl
  · have : d.get? (keyAt dir i) = none := (Dafny.Map.get?_eq_none_iff _ _).2 h2
    simp [h2, this]

theorem mem_rankDonet_rank (d : Dafny.Map PublicKey Time) {k : PublicKey}
    (h : k ∈ dir.keys) : rank dir k ∈ rankDonet dir d ↔ k ∈ d := by
  rw [mem_rankDonet, keyAt_rank h]
  exact ⟨fun h' => h'.2, fun h' => ⟨rank_lt h, h'⟩⟩

theorem rankDonet_get!_rank (d : Dafny.Map PublicKey Time) {k : PublicKey}
    (h : k ∈ dir.keys) : (rankDonet dir d).get! (rank dir k) = d.get! k := by
  rw [rankDonet_get! d (rank_lt h), keyAt_rank h]

theorem rankDonet_inj {d d' : Dafny.Map PublicKey Time}
    (h : ∀ k, k ∈ d → k ∈ dir.keys) (h' : ∀ k, k ∈ d' → k ∈ dir.keys)
    (he : rankDonet dir d = rankDonet dir d') : d = d' := by
  apply Dafny.Map.ext
  intro k
  by_cases hk : k ∈ dir.keys
  · have e := congrArg (fun m => Dafny.Map.get? m (rank dir k)) he
    simp only [rankDonet_get?, keyAt_rank hk, rank_lt hk, true_and] at e
    by_cases h1 : k ∈ d <;> by_cases h2 : k ∈ d' <;> simp [h1, h2] at e
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        ((Dafny.Map.mem_iff_get?_isSome _ _).1 h1)
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp
        ((Dafny.Map.mem_iff_get?_isSome _ _).1 h2)
      simp [Dafny.Map.get!, hv, hv'] at e
      rw [hv, hv', e]
    · rw [(Dafny.Map.get?_eq_none_iff _ _).2 h1,
        (Dafny.Map.get?_eq_none_iff _ _).2 h2]
  · have h1 : k ∉ d := fun hm => hk (h k hm)
    have h2 : k ∉ d' := fun hm => hk (h' k hm)
    rw [(Dafny.Map.get?_eq_none_iff _ _).2 h1,
      (Dafny.Map.get?_eq_none_iff _ _).2 h2]

theorem rankDonet_insert (d : Dafny.Map PublicKey Time) {k : PublicKey}
    (h : k ∈ dir.keys) (t : Time) :
    rankDonet dir (d.insert k t) = (rankDonet dir d).insert (rank dir k) t := by
  apply Dafny.Map.ext
  intro i
  rw [rankDonet_get?, Dafny.Map.get?_insert_eq, rankDonet_get?]
  by_cases hi : i = rank dir k
  · subst hi
    simp [keyAt_rank h, rank_lt h, Dafny.Map.get!]
  · have hne : keyAt dir i ≠ k ∨ ¬ i < dir.size := by
      by_cases hl : i < dir.size
      · left; intro he; apply hi; rw [← he, rank_keyAt hl]
      · right; exact hl
    rcases hne with hne | hne
    · simp only [hi, ite_false, Dafny.Map.mem_insert, hne, false_or]
      unfold Dafny.Map.get!
      rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hne]
    · simp [hi, hne]

end

theorem get_of_eq_some {α : Type} {o : Option α} {a : α} (hn : o = some a)
    (h : o.isSome = true) : o.get h = a := by
  subst hn; rfl

section Unfold
variable {N C NN : Type}

noncomputable def kInput (crypto : Network.Cryptosystem NN)
    (st : Network.State N) (dest : PublicKey) (ctx : C)
    (l : Network.LocalTransition NN) :
    Runtime.Input EnumeratedNetwork.Buffer C EnumeratedNetwork.LazySignature :=
  { sys := Network.procedures crypto (Network.honestNodes st.nodes)
      st.sched.signed
      (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
    env := ∅, ctx := ctx,
    evt := Network.transitionEvent crypto
      (Network.Transition.local_ dest ctx l) }

noncomputable def pInput (crypto : EnumeratedNetwork.Cryptosystem NN)
    (st : EnumeratedNetwork.State N) (dest : Nat) (ctx : C)
    (l : EnumeratedNetwork.LocalTransition NN) :
    Runtime.Input EnumeratedNetwork.Buffer C EnumeratedNetwork.LazySignature :=
  { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed
      (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
    env := ∅, ctx := ctx,
    evt :=
      EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l) }

theorem k_nextState_local_nok (crypto : Network.Cryptosystem NN)
    (handle : Network.Handler N C NN) (st : Network.State N)
    (dest : PublicKey) (ctx : C) (l : Network.LocalTransition NN)
    (h : ¬ Network.TransitionOk crypto st (.local_ dest ctx l)) :
    Network.nextState crypto handle st (.local_ dest ctx l) =
      { st with
        sched := Network.schedHandle crypto.directory st.sched
            (.local_ dest ctx l) } := by
  unfold Network.nextState
  rw [dite_eq_left h]
  cases l <;> rfl

theorem k_nextState_global_nok (crypto : Network.Cryptosystem NN)
    (handle : Network.Handler N C NN) (st : Network.State N)
    (g : Network.GlobalTransition)
    (h : ¬ Network.TransitionOk crypto st
      (.global g : Network.Transition C NN)) :
    Network.nextState crypto handle st
      (.global g : Network.Transition C NN) = st := by
  unfold Network.nextState
  rw [dite_eq_left h]

theorem k_nextState_local_ok (crypto : Network.Cryptosystem NN)
    (handle : Network.Handler N C NN) (st : Network.State N)
    (dest : PublicKey) (ctx : C) (l : Network.LocalTransition NN)
    (h : Network.TransitionOk crypto st (.local_ dest ctx l))
    (node : N) (hn : st.nodes dest = some node) :
    Network.nextState crypto handle st (.local_ dest ctx l) =
      { sched := Network.schedTransmit crypto
          (Network.schedHandle crypto.directory st.sched
            (.local_ dest ctx l))
          (handle node (kInput crypto st dest ctx l)).2 dest,
        nodes := Function.update st.nodes dest
          (some (handle node (kInput crypto st dest ctx l)).1) } := by
  unfold Network.nextState
  rw [dite_eq_right (not_not.2 h)]
  dsimp only
  rw [get_of_eq_some hn]
  rfl

theorem k_nextState_global_ok (crypto : Network.Cryptosystem NN)
    (handle : Network.Handler N C NN) (st : Network.State N)
    (g : Network.GlobalTransition) (h : Network.TransitionOk crypto st
      (.global g : Network.Transition C NN)) :
    Network.nextState crypto handle st
      (.global g : Network.Transition C NN) =
      match g with
      | .stabilize => { st with sched := { st.sched with stable := true } }
      | .tick =>
          { st with sched := { st.sched with time := st.sched.time + 1 } }
      | .noop => st := by
  unfold Network.nextState
  rw [dite_eq_right (not_not.2 h)]
  cases g <;> rfl

theorem p_nextState_local_nok (crypto : EnumeratedNetwork.Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler N C NN) (st : EnumeratedNetwork.State N)
    (dest : Nat) (ctx : C) (l : EnumeratedNetwork.LocalTransition NN)
    (h : ¬ EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)) :
    EnumeratedNetwork.nextState crypto addr handle st (.local_ dest ctx l) =
      { st with sched := EnumeratedNetwork.schedHandle st.sched
                 (.local_ dest ctx l) } := by
  unfold EnumeratedNetwork.nextState
  rw [dite_eq_left h]
  cases l <;> rfl

theorem p_nextState_global_nok (crypto : EnumeratedNetwork.Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler N C NN) (st : EnumeratedNetwork.State N)
    (g : EnumeratedNetwork.GlobalTransition)
    (h : ¬ EnumeratedNetwork.TransitionOk st (.global g : EnumeratedNetwork.Transition C NN)) :
    EnumeratedNetwork.nextState crypto addr handle st
      (.global g : EnumeratedNetwork.Transition C NN) = st := by
  unfold EnumeratedNetwork.nextState
  rw [dite_eq_left h]

theorem p_nextState_local_ok (crypto : EnumeratedNetwork.Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler N C NN) (st : EnumeratedNetwork.State N)
    (dest : Nat) (ctx : C) (l : EnumeratedNetwork.LocalTransition NN)
    (h : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l))
    (node : N) (hn : st.nodes[dest]! = some node) :
    EnumeratedNetwork.nextState crypto addr handle st (.local_ dest ctx l) =
      { sched := EnumeratedNetwork.schedTransmit crypto
          addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
          (handle node (pInput crypto st dest ctx l)).2 dest,
        nodes := st.nodes.set dest
          (some (handle node (pInput crypto st dest ctx l)).1) } := by
  unfold EnumeratedNetwork.nextState
  rw [dite_eq_right (not_not.2 h)]
  dsimp only
  rw [get_of_eq_some hn]
  rfl

theorem p_nextState_global_ok (crypto : EnumeratedNetwork.Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler N C NN) (st : EnumeratedNetwork.State N)
    (g : EnumeratedNetwork.GlobalTransition)
    (h : EnumeratedNetwork.TransitionOk st (.global g : EnumeratedNetwork.Transition C NN)) :
    EnumeratedNetwork.nextState crypto addr handle st (.global g : EnumeratedNetwork.Transition C NN) =
      match g with
      | .stabilize => { st with sched := { st.sched with stable := true } }
      | .tick =>
          { st with sched := { st.sched with time := st.sched.time + 1 } }
      | .noop => st := by
  unfold EnumeratedNetwork.nextState
  rw [dite_eq_right (not_not.2 h)]
  cases g <;> rfl

end Unfold

section Sched
variable {NN : Type}

theorem mem_of_keyOfAddress? {dir : Runtime.Directory} {a : Runtime.Address}
    {k : PublicKey} (h : dir.keyOfAddress? a = some k) : k ∈ dir.keys := by
  unfold Runtime.Directory.keyOfAddress? at h
  exact Runtime.Members.mem_ranked.mp (List.mem_of_find?_eq_some h)

theorem tickOk_ranked (dir : Runtime.Directory)
    (sched : Network.Schedule) : Network.TickOk sched dir ↔
      EnumeratedNetwork.TickOk (rankSchedule dir sched) dir.size := by
  unfold Network.TickOk EnumeratedNetwork.TickOk
  apply and_congr
  · unfold Network.MessageDeliveriesComplete
        EnumeratedNetwork.MessageDeliveriesComplete
    constructor
    · rintro h pe ⟨hpe, hd⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpe
      exact h e ⟨he, rank_lt_iff.mp hd⟩
    · rintro h e ⟨he, hd⟩
      exact h (rankEvent dir e) ⟨Finset.mem_image_of_mem _ he, rank_lt hd⟩
  · unfold Network.TimeoutDeliveriesComplete
      EnumeratedNetwork.TimeoutDeliveriesComplete
      Network.TimeoutDeliveryComplete EnumeratedNetwork.TimeoutDeliveryComplete
    constructor
    · rintro h i ⟨hs, hi⟩
      obtain ⟨h1, h2⟩ := h (keyAt dir i) ⟨hs, keyAt_mem hi⟩
      refine ⟨(mem_rankDonet _ _).2 ⟨hi, h1⟩, ?_⟩
      show sched.time ≤ (rankDonet dir sched.donet).get! i + sched.delay
      rw [rankDonet_get! _ hi]
      exact h2
    · rintro h k ⟨hs, hk⟩
      obtain ⟨h1, h2⟩ := h (rank dir k) ⟨hs, rank_lt hk⟩
      refine ⟨(mem_rankDonet_rank _ hk).1 h1, ?_⟩
      have h2' : sched.time ≤ (rankDonet dir sched.donet).get! (rank dir k) +
          sched.delay := h2
      rwa [rankDonet_get!_rank _ hk] at h2'

theorem image_sealMessages (dir : Runtime.Directory)
    (buf : Finset EnumeratedNetwork.Transmission) (k : PublicKey) :
    (Network.sealMessages buf k).image (rankEnvelope dir) =
      EnumeratedNetwork.sealMessages buf (rank dir k) := by
  simp only [Network.sealMessages, EnumeratedNetwork.sealMessages,
    Finset.biUnion_image, Dafny.Set.ofFn, Finset.image_image]
  rfl

theorem image_transmitMessages (crypto : Network.Cryptosystem NN)
    (buf : Finset EnumeratedNetwork.Transmission) (k : PublicKey) (time : Nat) :
    (Network.transmitMessages crypto buf k time).image
        (rankEvent crypto.directory) =
      EnumeratedNetwork.transmitMessages crypto.ranked crypto.addresses buf (rank crypto.directory k)
        time := by
  simp only [Network.transmitMessages, EnumeratedNetwork.transmitMessages,
    Finset.biUnion_image, Network.Cryptosystem.ranked_directory]
  apply Finset.biUnion_congr rfl
  intro x _
  cases h : crypto.directory.keyOfAddress? x.dest with
  | none => simp
  | some k' => simp [rank?_of_mem (mem_of_keyOfAddress? h), rankEvent]

theorem schedTransmit_ranked (crypto : Network.Cryptosystem NN)
    (S : Network.Schedule) (buf : Finset EnumeratedNetwork.Transmission)
    (k : PublicKey) :
    rankSchedule crypto.directory (Network.schedTransmit crypto S buf k) =
      EnumeratedNetwork.schedTransmit crypto.ranked crypto.addresses (rankSchedule crypto.directory S) buf
        (rank crypto.directory k) := by
  unfold Network.schedTransmit EnumeratedNetwork.schedTransmit
  by_cases hs : S.stable = true
  · simp only [hs, ↓reduceIte, rankSchedule, Finset.image_union,
      image_sealMessages, image_transmitMessages]
  · simp only [rankSchedule]
    simp [hs, Finset.image_union, image_sealMessages]

theorem image_sdiff_rankEvent (dir : Runtime.Directory)
    (A : Finset Network.MessageEvent) (m : Network.MessageEvent)
    (hA : ∀ e ∈ A, e.dest ∈ dir.keys ∧ e.src ∈ dir.keys) :
    (A \ {m}).image (rankEvent dir) =
      A.image (rankEvent dir) \ {rankEvent dir m} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨e, ⟨he, hne⟩, rfl⟩
    refine ⟨⟨e, he, rfl⟩, fun heq => hne ?_⟩
    obtain ⟨hd, hsrc⟩ := hA e he
    have h1 : rank dir e.dest = rank dir m.dest :=
        congrArg EnumeratedNetwork.MessageEvent.dest heq
    have h2 : rank dir e.src = rank dir m.src :=
        congrArg EnumeratedNetwork.MessageEvent.src heq
    have hd' : m.dest ∈ dir.keys := rank_lt_iff.mp (h1 ▸ rank_lt hd)
    have hs' : m.src ∈ dir.keys := rank_lt_iff.mp (h2 ▸ rank_lt hsrc)
    have e1 := rank_inj hd hd' h1
    have e2 := rank_inj hsrc hs' h2
    cases e; cases m
    simp only [rankEvent, EnumeratedNetwork.MessageEvent.mk.injEq] at heq e1 e2
    simp only [Network.MessageEvent.mk.injEq]
    exact ⟨heq.1, e1, e2, heq.2.2.2.1, heq.2.2.2.2⟩
  · rintro ⟨⟨e, he, rfl⟩, hne⟩
    exact ⟨e, ⟨he, fun h => hne (h ▸ rfl)⟩, rfl⟩

theorem schedHandle_ranked {C : Type} (dir : Runtime.Directory)
    (sched : Network.Schedule) (hm : MentionsSched dir sched)
    (dest : PublicKey) (ctx : C) (l : Network.LocalTransition NN)
    (hin : l.inert dir dest = false) :
    rankSchedule dir (Network.schedHandle dir sched (.local_ dest ctx l)) =
      EnumeratedNetwork.schedHandle (rankSchedule dir sched)
        (.local_ (rank dir dest) ctx (l.ranked dir)) := by
  cases l with
  | interrupt => rfl
  | timeout time =>
    have hd : dest ∈ dir.keys := by
      simpa [Network.LocalTransition.inert] using hin
    simp only [Network.schedHandle, EnumeratedNetwork.schedHandle, hd, ↓reduceIte,
      Network.LocalTransition.ranked, rankSchedule]
    have e1 : (rank dir dest ∉ rankDonet dir sched.donet ∨
        time > (rankDonet dir sched.donet).get! (rank dir dest)) ↔
        (dest ∉ sched.donet ∨ time > sched.donet.get! dest) := by
      rw [mem_rankDonet_rank _ hd, rankDonet_get!_rank _ hd]
    by_cases h1 : time ≤ sched.time
    · by_cases h2 : dest ∉ sched.donet ∨ time > sched.donet.get! dest
      · have h2' := e1.2 h2
        simp only [h1, h2, h2', ↓reduceIte, rankDonet_insert _ hd]
      · have h2' := mt e1.1 h2
        simp only [h1, h2, h2', ↓reduceIte]
    · simp only [h1, ↓reduceIte]
  | message created src msg presigs =>
    simp only [Network.schedHandle, EnumeratedNetwork.schedHandle,
      Network.LocalTransition.ranked, rankSchedule]
    rw [image_sdiff_rankEvent dir _ _ hm.2.2]
    rfl

theorem schedHandle_inert {C : Type} (dir : Runtime.Directory)
    (sched : Network.Schedule) (hm : MentionsSched dir sched)
    (dest : PublicKey) (ctx : C) (l : Network.LocalTransition NN)
    (hin : l.inert dir dest = true) :
    Network.schedHandle dir sched (.local_ dest ctx l) = sched := by
  cases l with
  | interrupt => simp [Network.LocalTransition.inert] at hin
  | timeout time =>
    have hd : dest ∉ dir.keys := by
      simpa [Network.LocalTransition.inert] using hin
    simp only [Network.schedHandle, hd, ↓reduceIte]
  | message created src msg presigs =>
    have hs : src ∉ dir.keys := by
      simpa [Network.LocalTransition.inert] using hin
    simp only [Network.schedHandle]
    rw [Finset.sdiff_singleton_eq_erase,
      Finset.erase_eq_of_notMem (fun h => hs (hm.2.2 _ h).2)]

end Sched

section Procs
variable {N NN : Type}

theorem verify_ranked (crypto : Network.Cryptosystem NN)
    (nodes : PublicKey → Option N) (signed : Finset Network.Envelope)
    (hs : ∀ e ∈ signed, e.src ∈ crypto.directory.keys) :
    EnumeratedNetwork.verifyKey crypto.ranked
        (EnumeratedNetwork.honestNodes (crypto.directory.ranked.map nodes))
        (signed.image (rankEnvelope crypto.directory)) =
      Network.verify crypto (Network.honestNodes nodes) signed := by
  funext pk m sig
  ext u
  unfold EnumeratedNetwork.verifyKey Network.verify
  simp only [Network.Cryptosystem.ranked_members]
  cases hr : crypto.directory.rank? pk with
  | none =>
    have hk : pk ∉ crypto.directory.keys := fun h => by
      rw [rank?_of_mem h] at hr; cases hr
    simp [hk]
  | some i =>
    have hk : pk ∈ crypto.directory.keys := mem_of_rank? hr
    have hi : rank crypto.directory pk = i := rank_of_rank? hr
    have hkey : crypto.directory.key? i = some pk :=
      Runtime.Members.key?_rank? hr
    have hlt : i < crypto.directory.size := hi ▸ rank_lt hk
    unfold EnumeratedNetwork.verify
    simp only [decide_eq_decide]
    have hv : EnumeratedNetwork.ValidSig crypto.ranked i m sig ↔
        Network.ValidSig crypto pk m sig := by
      simp [EnumeratedNetwork.ValidSig, Network.ValidSig, hkey]
    have hl : i <
        (EnumeratedNetwork.honestNodes (crypto.directory.ranked.map nodes)).length := by
      simpa [EnumeratedNetwork.honestNodes] using hlt
    have hh : (EnumeratedNetwork.honestNodes (crypto.directory.ranked.map nodes))[i]! =
        Network.honestNodes nodes pk := by
      rw [getElem!_pos
          (EnumeratedNetwork.honestNodes (crypto.directory.ranked.map nodes)) i hl]
      simp [EnumeratedNetwork.honestNodes, Network.honestNodes, getElem_ranked,
        keyAt, hkey]
    have he :
        EnumeratedNetwork.Envelope.mk i m ∈ signed.image (rankEnvelope crypto.directory) ↔
        Network.Envelope.mk pk m ∈ signed := by
      constructor
      · intro h
        obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
        have h1 : rank crypto.directory e.src = i :=
            congrArg EnumeratedNetwork.Envelope.src heq
        have h2 : e.msg = m := congrArg EnumeratedNetwork.Envelope.msg heq
        have : e.src = pk := rank_inj (hs e he) hk (h1.trans hi.symm)
        cases e
        simp only at this h2
        subst this h2
        exact he
      · intro h
        exact Finset.mem_image.mpr ⟨_, h, by simp [rankEnvelope, hi]⟩
    rw [hv, hh, he]
    simp [hk, hl]

theorem procedures_ranked (crypto : Network.Cryptosystem NN)
    (nodes : PublicKey → Option N) (signed : Finset Network.Envelope)
    (hs : ∀ e ∈ signed, e.src ∈ crypto.directory.keys) (time : Time) :
    EnumeratedNetwork.procedures crypto.ranked
        (EnumeratedNetwork.honestNodes (crypto.directory.ranked.map nodes))
        (signed.image (rankEnvelope crypto.directory)) time =
      Network.procedures crypto (Network.honestNodes nodes) signed
        time := by
  unfold EnumeratedNetwork.procedures Network.procedures
  rw [verify_ranked crypto nodes signed hs]
  rfl

end Procs

section Inj

theorem rankEnvelope_inj {dir : Runtime.Directory} {a b : Network.Envelope}
    (ha : a.src ∈ dir.keys) (hb : b.src ∈ dir.keys)
    (h : rankEnvelope dir a = rankEnvelope dir b) : a = b := by
  obtain ⟨as, am⟩ := a
  obtain ⟨bs, bm⟩ := b
  simp only [rankEnvelope, EnumeratedNetwork.Envelope.mk.injEq] at h
  have := rank_inj ha hb h.1
  simp only at this
  rw [this, h.2]

theorem rankEvent_inj {dir : Runtime.Directory}
    {a b : Network.MessageEvent}
    (ha : a.dest ∈ dir.keys ∧ a.src ∈ dir.keys)
    (hb : b.dest ∈ dir.keys ∧ b.src ∈ dir.keys)
    (h : rankEvent dir a = rankEvent dir b) : a = b := by
  obtain ⟨ac, ad, as, am, ag⟩ := a
  obtain ⟨bc, bd, bs, bm, bg⟩ := b
  simp only [rankEvent, EnumeratedNetwork.MessageEvent.mk.injEq] at h
  have e1 := rank_inj ha.1 hb.1 h.2.1
  have e2 := rank_inj ha.2 hb.2 h.2.2.1
  simp only at e1 e2
  rw [h.1, e1, e2, h.2.2.2.1, h.2.2.2.2]

theorem image_injOn {α β : Type} [DecidableEq β] (f : α → β) (P : α → Prop)
    (hf : ∀ a b, P a → P b → f a = f b → a = b) {A B : Finset α}
    (hA : ∀ a ∈ A, P a) (hB : ∀ b ∈ B, P b) (h : A.image f = B.image f) :
    A = B := by
  ext a
  constructor
  · intro ha
    have : f a ∈ B.image f := h ▸ Finset.mem_image_of_mem f ha
    obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp this
    rwa [hf a b (hA a ha) (hB b hb) hfb.symm]
  · intro hb
    have : f a ∈ A.image f := h.symm ▸ Finset.mem_image_of_mem f hb
    obtain ⟨a', ha', hfa⟩ := Finset.mem_image.mp this
    rwa [hf a a' (hB a hb) (hA a' ha') hfa.symm]

theorem nodes_ranked_getElem! {N : Type} {dir : Runtime.Directory}
    (nodes : PublicKey → Option N) {k : PublicKey} (hk : k ∈ dir.keys) :
    (dir.ranked.map nodes)[rank dir k]! = nodes k := by
  have hl : rank dir k < (dir.ranked.map nodes).length := by
    simpa using rank_lt hk
  rw [getElem!_pos (dir.ranked.map nodes) (rank dir k) hl]
  simp [getElem_ranked, keyAt_rank hk]

theorem rankState_inj {N : Type} {dir : Runtime.Directory}
    {s t : Network.State N} (hs : Mentions dir s) (ht : Mentions dir t)
    (he : rankState dir s = rankState dir t) : s = t := by
  obtain ⟨⟨a1, b1, c1, d1, e1, f1⟩, n1⟩ := s
  obtain ⟨⟨a2, b2, c2, d2, e2, f2⟩, n2⟩ := t
  have hn : n1 = n2 := by
    funext k
    by_cases hk : k ∈ dir.keys
    · have := congrArg (fun st : EnumeratedNetwork.State N => st.nodes[rank dir k]!) he
      simpa [rankState, nodes_ranked_getElem! _ hk] using this
    · exact (hs.2 k hk).trans (ht.2 k hk).symm
  have hsched := congrArg EnumeratedNetwork.State.sched he
  simp only [rankState, rankSchedule, EnumeratedNetwork.Schedule.mk.injEq] at hsched
  obtain ⟨rfl, rfl, rfl, hsg, hpm, hdn⟩ := hsched
  have h1 : d1 = d2 :=
    image_injOn (rankEnvelope dir) (fun e => e.src ∈ dir.keys)
    (fun a b ha hb => rankEnvelope_inj ha hb) hs.1.2.1 ht.1.2.1 hsg
  have h2 : e1 = e2 := image_injOn (rankEvent dir)
    (fun e => e.dest ∈ dir.keys ∧ e.src ∈ dir.keys)
    (fun a b ha hb => rankEvent_inj ha hb) hs.1.2.2 ht.1.2.2 hpm
  have h3 : f1 = f2 := rankDonet_inj hs.1.1 ht.1.1 hdn
  subst h1 h2 h3 hn
  rfl

end Inj

section Mentions
variable {N C NN : Type}

theorem src_of_mem_sealMessages {buf : Finset EnumeratedNetwork.Transmission}
    {k : PublicKey} {e : Network.Envelope}
    (h : e ∈ Network.sealMessages buf k) : e.src = k := by
  unfold Network.sealMessages at h
  simp only [Finset.mem_biUnion, Dafny.Set.mem_ofFn] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

theorem of_mem_transmitMessages (crypto : Network.Cryptosystem NN)
    {buf : Finset EnumeratedNetwork.Transmission} {k : PublicKey} {time : Nat}
    {e : Network.MessageEvent}
    (h : e ∈ Network.transmitMessages crypto buf k time) :
    e.dest ∈ crypto.directory.keys ∧ e.src = k := by
  unfold Network.transmitMessages at h
  rw [Finset.mem_biUnion] at h
  obtain ⟨x, _, hx⟩ := h
  split at hx
  · rename_i k' hk'
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨mem_of_keyOfAddress? hk', rfl⟩
  · simp at hx

theorem mentionsSched_schedHandle (dir : Runtime.Directory)
    (sched : Network.Schedule) (hm : MentionsSched dir sched)
    (tr : Network.Transition C NN) :
    MentionsSched dir (Network.schedHandle dir sched tr) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact hm
  · cases l with
    | interrupt => exact hm
    | timeout time =>
      simp only [Network.schedHandle]
      split_ifs with hd
      all_goals first
        | exact hm
        | exact ⟨fun k hk => by
            rcases (Dafny.Map.mem_insert _ _ _ _).1 hk with rfl | hk
            exacts [hd, hm.1 k hk], hm.2.1, hm.2.2⟩
    | message created src msg presigs =>
      exact ⟨hm.1, hm.2.1, fun e he => hm.2.2 e (Finset.mem_sdiff.1 he).1⟩

theorem mentionsSched_schedTransmit (crypto : Network.Cryptosystem NN)
    (S : Network.Schedule) (buf : Finset EnumeratedNetwork.Transmission)
    {k : PublicKey} (hk : k ∈ crypto.directory.keys)
    (hm : MentionsSched crypto.directory S) : MentionsSched crypto.directory
      (Network.schedTransmit crypto S buf k) := by
  have hsg : ∀ e ∈ S.signed ∪ Network.sealMessages buf k,
      e.src ∈ crypto.directory.keys := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · exact hm.2.1 e he
    · rw [src_of_mem_sealMessages he]; exact hk
  unfold Network.schedTransmit
  split
  · refine ⟨hm.1, hsg, fun e he => ?_⟩
    rcases Finset.mem_union.1 he with he | he
    · exact hm.2.2 e he
    · obtain ⟨h1, h2⟩ := of_mem_transmitMessages crypto he
      exact ⟨h1, h2 ▸ hk⟩
  · exact ⟨hm.1, hsg, hm.2.2⟩

theorem mentions_next (crypto : Network.Cryptosystem NN)
    (handle : Network.Handler N C NN) (st : Network.State N)
    (tr : Network.Transition C NN) (hm : Mentions crypto.directory st) :
    Mentions crypto.directory (Network.nextState crypto handle st tr) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · by_cases hok : Network.TransitionOk crypto st
        (.global g : Network.Transition C NN)
    · rw [k_nextState_global_ok _ _ _ _ hok]
      cases g <;> exact hm
    · rw [k_nextState_global_nok _ _ _ _ hok]
      exact hm
  · by_cases hok : Network.TransitionOk crypto st (.local_ dest ctx l)
    · obtain ⟨node, hn⟩ := Option.isSome_iff_exists.mp hok.2.1
      rw [k_nextState_local_ok _ _ _ _ _ _ hok node hn]
      refine ⟨mentionsSched_schedTransmit _ _ _ hok.1
        (mentionsSched_schedHandle _ _ hm.1 _), fun k hk => ?_⟩
      have hne : k ≠ dest := fun h => hk (by rw [h]; exact hok.1)
      show Function.update st.nodes dest _ k = none
      rw [Function.update_of_ne hne]
      exact hm.2 k hk
    · rw [k_nextState_local_nok _ _ _ _ _ _ hok]
      exact ⟨mentionsSched_schedHandle _ _ hm.1 _, hm.2⟩

theorem mentions_init {PP : Type} (init : Runtime.Initializer PP N)
    (crypto : Network.Cryptosystem NN) (params : PublicKey → Option PP)
    (st : Network.State N) (h : Network.Init init crypto params st) :
    Mentions crypto.directory st := by
  obtain ⟨⟨_, hs, hp, hd⟩, hn⟩ := h
  have hs' := Finset.card_eq_zero.mp hs
  have hp' := Finset.card_eq_zero.mp hp
  have hd' : st.sched.donet.keys = ∅ := by
    rw [Dafny.Map.size_eq_card_keys] at hd
    exact Finset.card_eq_zero.mp hd
  refine ⟨⟨fun k hk => ?_, fun e he => ?_, fun e he => ?_⟩, fun k hk => ?_⟩
  · rw [← Dafny.Map.mem_keys, hd'] at hk; simp at hk
  · rw [hs'] at he; simp at he
  · rw [hp'] at he; simp at he
  · rw [hn]; simp [Network.initNodes, hk]

end Mentions

section Step
variable {N C NN : Type}

theorem nodes_update_ranked (dir : Runtime.Directory)
    (nodes : PublicKey → Option N) {dest : PublicKey} (hd : dest ∈ dir.keys)
    (v : Option N) : dir.ranked.map (Function.update nodes dest v) =
      (dir.ranked.map nodes).set (rank dir dest) v := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < dir.ranked.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_set, getElem_ranked hj]
  by_cases hjd : rank dir dest = j
  · subst hjd; simp [keyAt_rank hd]
  · have : keyAt dir j ≠ dest := fun he =>
      hjd (by rw [← he, rank_keyAt (by simpa using hj)])
    simp [hjd, Function.update_of_ne this]

theorem transitionOk_ranked_local (crypto : Network.Cryptosystem NN)
    (st : Network.State N) (dest : PublicKey) (ctx : C)
    (l : Network.LocalTransition NN)
    (hin : l.inert crypto.directory dest = false) :
    EnumeratedNetwork.TransitionOk (rankState crypto.directory st)
        (.local_ (rank crypto.directory dest) ctx (l.ranked crypto.directory)) ↔
      Network.TransitionOk crypto st (.local_ dest ctx l) := by
  by_cases hd : dest ∈ crypto.directory.keys
  · have hl : rank crypto.directory dest <
        (rankState crypto.directory st).nodes.length := by
      simpa [rankState] using rank_lt hd
    have hn :
        (rankState crypto.directory st).nodes[rank crypto.directory dest]! =
        st.nodes dest := nodes_ranked_getElem! _ hd
    simp only [EnumeratedNetwork.TransitionOk, Network.TransitionOk, hl, hn, hd,
      true_and]
    cases l with
    | interrupt => rfl
    | timeout time => rfl
    | message created src msg presigs =>
      have hs : src ∈ crypto.directory.keys := by
        simpa [Network.LocalTransition.inert] using hin
      simp [Network.LocalTransition.ranked, hs]
  · have hl : ¬ rank crypto.directory dest <
        (rankState crypto.directory st).nodes.length := by
      simp [rankState, rank_of_not_mem hd]
    simp only [EnumeratedNetwork.TransitionOk, Network.TransitionOk, hl, hd,
      false_and]

theorem transitionOk_ranked_global (crypto : Network.Cryptosystem NN)
    (st : Network.State N) (g : Network.GlobalTransition) :
    EnumeratedNetwork.TransitionOk (rankState crypto.directory st)
        (.global g : EnumeratedNetwork.Transition C NN) ↔
      Network.TransitionOk crypto st
        (.global g : Network.Transition C NN) := by
  have hl : (rankState crypto.directory st).nodes.length =
      crypto.directory.size := by simp [rankState]
  simp only [EnumeratedNetwork.TransitionOk, Network.TransitionOk, hl]
  rw [tickOk_ranked]
  rfl

theorem signMessages_ranked (crypto : Network.Cryptosystem NN)
    (presigs : List (EnumeratedNetwork.Message × NN)) {src : PublicKey}
    (hs : src ∈ crypto.directory.keys) :
    EnumeratedNetwork.signMessages crypto.ranked presigs (rank crypto.directory src) =
      Network.signMessages crypto presigs src := by
  have : (crypto.directory.key? (rank crypto.directory src)).getD default =
      src := keyAt_rank hs
  simp only [EnumeratedNetwork.signMessages, Network.signMessages,
    Network.Cryptosystem.ranked_sig, this]

theorem input_ranked (crypto : Network.Cryptosystem NN)
    (st : Network.State N) (hm : Mentions crypto.directory st)
    (dest : PublicKey) (hd : dest ∈ crypto.directory.keys) (ctx : C)
    (l : Network.LocalTransition NN)
    (hin : l.inert crypto.directory dest = false) :
    pInput crypto.ranked (rankState crypto.directory st)
        (rank crypto.directory dest) ctx (l.ranked crypto.directory) =
      kInput crypto st dest ctx l := by
  have ht : (if rank crypto.directory dest ∈
      (rankState crypto.directory st).sched.donet
      then (rankState crypto.directory st).sched.donet.get!
            (rank crypto.directory dest)
      else 0) =
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) :=
            by
    show
      (if rank crypto.directory dest ∈ rankDonet crypto.directory st.sched.donet
      then (rankDonet crypto.directory st.sched.donet).get!
            (rank crypto.directory dest)
      else 0) = _
    simp only [mem_rankDonet_rank _ hd, rankDonet_get!_rank _ hd]
  have he : EnumeratedNetwork.transitionEvent crypto.ranked
      (EnumeratedNetwork.Transition.local_ (rank crypto.directory dest) ctx
        (l.ranked crypto.directory)) =
      Network.transitionEvent crypto
        (Network.Transition.local_ dest ctx l) := by
    cases l with
    | interrupt => rfl
    | timeout time => rfl
    | message created src msg presigs =>
      have hs : src ∈ crypto.directory.keys := by
        simpa [Network.LocalTransition.inert] using hin
      simp only [EnumeratedNetwork.transitionEvent, Network.transitionEvent,
        Network.LocalTransition.ranked]
      rw [← signMessages_ranked crypto presigs hs]
      rfl
  unfold pInput kInput
  rw [ht, he]
  simp only [rankState, rankSchedule]
  rw [procedures_ranked crypto st.nodes st.sched.signed hm.1.2.1]

theorem rankState_nextState (crypto : Network.Cryptosystem NN)
    (handle : Network.Handler N C NN) (st : Network.State N)
    (tr : Network.Transition C NN) (hm : Mentions crypto.directory st) :
    rankState crypto.directory (Network.nextState crypto handle st tr) =
      EnumeratedNetwork.nextState crypto.ranked crypto.addresses handle (rankState crypto.directory st)
        (tr.ranked crypto.directory) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · rw [Network.Transition.ranked_global]
    by_cases hok : Network.TransitionOk crypto st
        (.global g : Network.Transition C NN)
    · rw [k_nextState_global_ok _ _ _ _ hok, p_nextState_global_ok _ _ _ _ _
        ((transitionOk_ranked_global crypto st g).2 hok)]
      cases g <;> rfl
    · rw [k_nextState_global_nok _ _ _ _ hok, p_nextState_global_nok _ _ _ _ _
        (mt (transitionOk_ranked_global crypto st g).1 hok)]
  · rw [Network.Transition.ranked_local_,
      show (crypto.directory.rank? dest).getD crypto.directory.size =
        rank crypto.directory dest from rfl]
    cases hin : l.inert crypto.directory dest
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hok : Network.TransitionOk crypto st (.local_ dest ctx l)
      · have hd : dest ∈ crypto.directory.keys := hok.1
        obtain ⟨node, hn⟩ := Option.isSome_iff_exists.mp hok.2.1
        have hn' :
            (rankState crypto.directory st).nodes[rank crypto.directory dest]! =
            some node := (nodes_ranked_getElem! _ hd).trans hn
        rw [k_nextState_local_ok _ _ _ _ _ _ hok node hn,
          p_nextState_local_ok _ _ _ _ _ _ _
            ((transitionOk_ranked_local crypto st dest ctx l hin).2 hok) node
              hn',
          input_ranked crypto st hm dest hd ctx l hin]
        show EnumeratedNetwork.State.mk _ _ = _
        congr 1
        · rw [schedTransmit_ranked, schedHandle_ranked _ _ hm.1 dest ctx l hin]
          rfl
        · exact nodes_update_ranked _ _ hd _
      · rw [k_nextState_local_nok _ _ _ _ _ _ hok,
          p_nextState_local_nok _ _ _ _ _ _ _
          (mt (transitionOk_ranked_local crypto st dest ctx l hin).1 hok)]
        show EnumeratedNetwork.State.mk _ _ = _
        rw [schedHandle_ranked _ _ hm.1 dest ctx l hin]
        rfl
    · simp only [↓reduceIte]
      have hnok :
          ¬ Network.TransitionOk crypto st (.local_ dest ctx l) := by
        intro hok
        cases l with
        | interrupt => simp [Network.LocalTransition.inert] at hin
        | timeout time =>
          simp [Network.LocalTransition.inert] at hin
          exact hin hok.1
        | message created src msg presigs =>
          simp [Network.LocalTransition.inert] at hin
          exact hin hok.2.2
      rw [k_nextState_local_nok _ _ _ _ _ _ hnok, p_nextState_global_ok _ _ _ _ _
        (by simp [EnumeratedNetwork.TransitionOk])]
      show EnumeratedNetwork.State.mk _ _ = _
      rw [schedHandle_inert _ _ hm.1 dest ctx l hin]
      rfl

theorem rankState_init {PP : Type} (init : Runtime.Initializer PP N)
    (crypto : Network.Cryptosystem NN) (params : PublicKey → Option PP)
    (st : Network.State N) (h : Network.Init init crypto params st) :
    EnumeratedNetwork.Init init (Network.Params.ranked crypto.directory params)
      (rankState crypto.directory st) := by
  obtain ⟨⟨ht, hs, hp, hd⟩, hn⟩ := h
  have hd' : st.sched.donet.keys = ∅ := by
    rw [Dafny.Map.size_eq_card_keys] at hd
    exact Finset.card_eq_zero.mp hd
  refine ⟨⟨ht, ?_, ?_, ?_⟩, ?_⟩
  · simp [rankState, rankSchedule, Finset.card_eq_zero.mp hs]
  · simp [rankState, rankSchedule, Finset.card_eq_zero.mp hp]
  · show (rankDonet crypto.directory st.sched.donet).size = 0
    rw [Dafny.Map.size_eq_card_keys, Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    rw [Dafny.Map.mem_keys, mem_rankDonet] at hi
    have := hi.2
    rw [← Dafny.Map.mem_keys, hd'] at this
    simp at this
  · show crypto.directory.ranked.map st.nodes = _
    rw [hn]
    apply List.ext_getElem
        (by simp [EnumeratedNetwork.initNodes, Network.Params.ranked])
    intro j h1 h2
    have hj : j < crypto.directory.ranked.length := by simpa using h1
    have hk : crypto.directory.ranked[j] ∈ crypto.directory.keys :=
      Runtime.Members.mem_ranked.mp (List.getElem_mem hj)
    simp only [List.getElem_map, EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen,
      Network.initNodes, hk, ↓reduceIte, Network.Params.ranked,
      Fin.getElem_fin]
    cases params crypto.directory.ranked[j] <;> rfl

end Step

section Fair
variable {N C NN : Type}

open Classical in
theorem unrankTask_messageF {dir : Runtime.Directory} {m : EnumeratedNetwork.MessageEvent}
    (hex : ∃ e : Network.MessageEvent, e.dest ∈ dir.keys ∧
        e.src ∈ dir.keys ∧ rankEvent dir e = m) :
    unrankTask dir (.messageF m) = .messageF (Classical.choose hex) := by
  show (if h : ∃ e : Network.MessageEvent, e.dest ∈ dir.keys ∧
        e.src ∈ dir.keys ∧ rankEvent dir e = m then
      Network.Task.messageF (Classical.choose h)
    else .messageF default) = _
  exact dite_eq_left hex

theorem ranked_ne_tick (dir : Runtime.Directory)
    (tr : Network.Transition C NN)
    (h : tr ≠ .global .tick) : tr.ranked dir ≠ .global .tick := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · simpa using h
  · rw [Network.Transition.ranked_local_]
    split <;> simp

theorem filterTransition_ranked (dir : Runtime.Directory)
    (st : Network.State N) (tr : Network.Transition C NN) :
    (KeyedNetworkAbstraction.filterTransition dir st tr).ranked dir =
      NetworkAbstraction.filterTransition (rankState dir st)
      (tr.ranked dir) := by
  unfold KeyedNetworkAbstraction.filterTransition
      NetworkAbstraction.filterTransition
  by_cases htr : tr = .global .tick
  · subst htr
    have hl : (rankState dir st).nodes.length = dir.size := by simp [rankState]
    have e : EnumeratedNetwork.TickOk (rankState dir st).sched dir.size ↔
        Network.TickOk st.sched dir := (tickOk_ranked dir st.sched).symm
    rw [hl]
    by_cases hT : Network.TickOk st.sched dir
    · simp [hT, e.2 hT]
    · simp [hT, mt e.1 hT]
  · have h' := ranked_ne_tick dir tr htr
    simp [htr, h']

theorem nextState_filterTransition (crypto : Network.Cryptosystem NN)
    (handle : Network.Handler N C NN) (st : Network.State N)
    (tr : Network.Transition C NN) :
    Network.nextState crypto handle st
        (KeyedNetworkAbstraction.filterTransition crypto.directory st tr) =
      Network.nextState crypto handle st tr := by
  unfold KeyedNetworkAbstraction.filterTransition
  split
  · rename_i h
    obtain ⟨hT, rfl⟩ := h
    rw [k_nextState_global_ok _ _ _ _ (by simp [Network.TransitionOk]),
      k_nextState_global_nok _ _ _ _
        (by simpa [Network.TransitionOk] using hT)]
  · rfl

theorem fair_unrank (crypto : Network.Cryptosystem NN)
    (st : Network.State N) (hm : Mentions crypto.directory st)
    (task : EnumeratedNetwork.Task) (tr : Network.Transition C NN)
    (h : Network.Fair crypto (unrankTask crypto.directory task) st tr) :
    TerminalSpec.Fair (EnumeratedNetwork.Fair (Node := N) (Argument := C) (Nonce := NN))
      task (rankState crypto.directory st) (tr.ranked crypto.directory) := by
  cases task with
  | stabilizeF =>
    left
    rcases tr with g | ⟨dest, ctx, l⟩
    · cases g <;> simp_all [unrankTask, Network.Fair, EnumeratedNetwork.Fair]
    · simp [unrankTask, Network.Fair] at h
  | tickF =>
    left
    rcases tr with g | ⟨dest, ctx, l⟩
    · cases g <;> simp_all [unrankTask, Network.Fair, EnumeratedNetwork.Fair]
    · simp [unrankTask, Network.Fair] at h
  | timeoutF i =>
    by_cases hi : i < crypto.directory.size
    · left
      rcases tr with g | ⟨dest, ctx, l⟩
      · simp [unrankTask, Network.Fair] at h
      · cases l with
        | timeout time =>
          simp only [unrankTask, Network.Fair] at h
          obtain ⟨rfl, hk, ht, hdn⟩ := h
          have hin :
              (Network.LocalTransition.timeout (Nonce := NN) time).inert
              crypto.directory (keyAt crypto.directory i) = false := by
            simp [Network.LocalTransition.inert, hk]
          rw [Network.Transition.ranked_local_, hin]
          simp only [Bool.false_eq_true, ↓reduceIte, EnumeratedNetwork.Fair,
            Network.LocalTransition.ranked]
          have hr : (crypto.directory.rank? (keyAt crypto.directory i)).getD
              crypto.directory.size = i := rank_keyAt hi
          rw [hr]
          refine ⟨rfl, by simpa [rankState] using hi, ht, fun hmem => ?_⟩
          have hmem' : i ∈ rankDonet crypto.directory st.sched.donet := hmem
          have := hdn ((mem_rankDonet _ _).1 hmem').2
          show time > (rankDonet crypto.directory st.sched.donet).get! i
          rwa [rankDonet_get! _ hi]
        | interrupt => simp [unrankTask, Network.Fair] at h
        | message => simp [unrankTask, Network.Fair] at h
    · right
      intro tr0 hf
      rcases tr0 with g | ⟨dest, ctx, l⟩
      · simp [EnumeratedNetwork.Fair] at hf
      · cases l with
        | timeout time =>
          simp only [EnumeratedNetwork.Fair] at hf
          obtain ⟨rfl, hl, -⟩ := hf
          exact hi (by simpa [rankState] using hl)
        | interrupt => simp [EnumeratedNetwork.Fair] at hf
        | message => simp [EnumeratedNetwork.Fair] at hf
  | messageF m =>
    by_cases hex : ∃ e :
        Network.MessageEvent, e.dest ∈ crypto.directory.keys ∧
        e.src ∈ crypto.directory.keys ∧ rankEvent crypto.directory e = m
    · left
      have hspec := Classical.choose_spec hex
      have hu := unrankTask_messageF hex
      obtain ⟨e0, he0⟩ : ∃ e0, Classical.choose hex = e0 := ⟨_, rfl⟩
      rw [he0] at hspec hu
      rw [hu] at h
      rcases tr with g | ⟨dest, ctx, l⟩
      · simp [Network.Fair] at h
      · cases l with
        | message created src msg presigs =>
          simp only [Network.Fair] at h
          obtain ⟨hmem, rfl, rfl, rfl, rfl, hsig⟩ := h
          have hin :
              (Network.LocalTransition.message (Nonce := NN) e0.created
              e0.src e0.msg presigs).inert crypto.directory e0.dest =
                false := by
            simp [Network.LocalTransition.inert, hspec.2.1]
          rw [Network.Transition.ranked_local_, hin]
          simp only [Bool.false_eq_true, ↓reduceIte, EnumeratedNetwork.Fair,
            Network.LocalTransition.ranked]
          obtain ⟨-, -, hm0⟩ := hspec
          subst hm0
          exact ⟨Finset.mem_image_of_mem _ hmem, rfl, rfl, rfl, rfl, hsig⟩
        | interrupt => simp [Network.Fair] at h
        | timeout => simp [Network.Fair] at h
    · right
      intro tr0 hf
      rcases tr0 with g | ⟨dest, ctx, l⟩
      · simp [EnumeratedNetwork.Fair] at hf
      · cases l with
        | message created src msg presigs =>
          simp only [EnumeratedNetwork.Fair] at hf
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf.1
          exact hex ⟨e, (hm.1.2.2 e he).1, (hm.1.2.2 e he).2, rfl⟩
        | interrupt => simp [EnumeratedNetwork.Fair] at hf
        | timeout => simp [EnumeratedNetwork.Fair] at hf

theorem enabled_unrank (crypto : Network.Cryptosystem NN)
    (st : Network.State N) (hm : Mentions crypto.directory st)
    (task : EnumeratedNetwork.Task) (ptr : EnumeratedNetwork.Transition C NN)
    (hp : EnumeratedNetwork.Fair task (rankState crypto.directory st) ptr) :
    ∃ tr : Network.Transition C NN,
      Network.Fair crypto (unrankTask crypto.directory task) st tr := by
  cases task with
  | stabilizeF =>
     exact ⟨.global .stabilize, by simp [unrankTask, Network.Fair]⟩
  | tickF => exact ⟨.global .tick, by simp [unrankTask, Network.Fair]⟩
  | timeoutF i =>
    rcases ptr with g | ⟨dest, ctx, l⟩
    · simp [EnumeratedNetwork.Fair] at hp
    · cases l with
      | timeout time =>
        simp only [EnumeratedNetwork.Fair] at hp
        obtain ⟨rfl, hl, ht, hdn⟩ := hp
        have hi : dest < crypto.directory.size := by simpa [rankState] using hl
        refine ⟨.local_ (keyAt crypto.directory dest) ctx (.timeout time), ?_⟩
        show keyAt crypto.directory dest = keyAt crypto.directory dest ∧
          keyAt crypto.directory dest ∈ crypto.directory.keys ∧
            time ≤ st.sched.time ∧
          (keyAt crypto.directory dest ∈ st.sched.donet →
            time > st.sched.donet.get! (keyAt crypto.directory dest))
        refine ⟨rfl, keyAt_mem hi, ht, fun hmem => ?_⟩
        have := hdn ((mem_rankDonet _ _).2 ⟨hi, hmem⟩)
        have e : (rankState crypto.directory st).sched.donet.get! dest =
            st.sched.donet.get! (keyAt crypto.directory dest) :=
          rankDonet_get! _ hi
        rwa [e] at this
      | interrupt => simp [EnumeratedNetwork.Fair] at hp
      | message => simp [EnumeratedNetwork.Fair] at hp
  | messageF m =>
    rcases ptr with g | ⟨dest, ctx, l⟩
    · simp [EnumeratedNetwork.Fair] at hp
    · cases l with
      | message created src msg presigs =>
        simp only [EnumeratedNetwork.Fair] at hp
        obtain ⟨hmem, -, -, -, -, hsig⟩ := hp
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hmem
        have hex : ∃ e' :
            Network.MessageEvent, e'.dest ∈ crypto.directory.keys ∧
            e'.src ∈ crypto.directory.keys ∧
            rankEvent crypto.directory e' = rankEvent crypto.directory e :=
          ⟨e, (hm.1.2.2 e he).1, (hm.1.2.2 e he).2, rfl⟩
        have hspec := Classical.choose_spec hex
        have he0 : Classical.choose hex = e :=
          rankEvent_inj ⟨hspec.1, hspec.2.1⟩ (hm.1.2.2 e he) hspec.2.2
        have hu := unrankTask_messageF hex
        rw [he0] at hu
        rw [hu]
        refine ⟨.local_ e.dest ctx (.message e.created e.src e.msg presigs), ?_⟩
        show e ∈ st.sched.pendingm ∧ e.dest = e.dest ∧ e.created = e.created ∧
          e.src = e.src ∧ e.msg = e.msg ∧
            Network.presigsMessages presigs = e.sigs
        exact ⟨he, rfl, rfl, rfl, rfl, hsig⟩
      | interrupt => simp [EnumeratedNetwork.Fair] at hp
      | timeout => simp [EnumeratedNetwork.Fair] at hp

theorem terminalFair_unrank (crypto : Network.Cryptosystem NN)
    (st : Network.State N) (hm : Mentions crypto.directory st)
    (task : EnumeratedNetwork.Task) (tr : Network.Transition C NN)
    (h : TerminalSpec.Fair (Network.Fair crypto)
      (unrankTask crypto.directory task) st tr) :
    TerminalSpec.Fair (EnumeratedNetwork.Fair (Node := N) (Argument := C) (Nonce := NN))
      task (rankState crypto.directory st) (tr.ranked crypto.directory) := by
  rcases h with h | h
  · exact fair_unrank crypto st hm task tr h
  · right
    intro ptr hp
    obtain ⟨tr0, h0⟩ := enabled_unrank crypto st hm task ptr hp
    exact h tr0 h0

end Fair

section Interface
variable {N M NN Res AS : Type}

theorem forall_get_iff {α : Type} {A : Prop} (hA : A) {o o' : Option α}
    (e : o' = o) (Q : α → Prop) : (∀ h : o.isSome = true, Q (o.get h)) ↔
      (∀ h : A ∧ o'.isSome = true, Q (o'.get h.2)) := by
  subst e
  exact ⟨fun H h => H h.2, fun H h => H ⟨hA, h⟩⟩

theorem interfaceOkAt_ranked (qy : AbstractNetwork.Interface N M Res)
    (crypto : Network.Cryptosystem NN) (codec : Codec.Bytes M)
    (qprop : AS → Runtime.NodeID → Runtime.Event → Res → Prop)
    (st : Network.State N) (hm : Mentions crypto.directory st) (ast : AS)
    {k : PublicKey} (hk : k ∈ crypto.directory.keys) (evt : Runtime.Event) :
    KeyedAbstractNetwork.InterfaceOkAt qy crypto codec qprop k evt st ast ↔
      AbstractNetwork.InterfaceOkAt qy crypto.ranked codec qprop
        (rank crypto.directory k) evt (rankState crypto.directory st) ast := by
  have ht :
      (if rank crypto.directory k ∈ (rankState crypto.directory st).sched.donet
      then (rankState crypto.directory st).sched.donet.get!
            (rank crypto.directory k)
      else 0) = (if k ∈ st.sched.donet then st.sched.donet.get! k else 0) := by
    show (if rank crypto.directory k ∈ rankDonet crypto.directory st.sched.donet
      then (rankDonet crypto.directory st.sched.donet).get!
            (rank crypto.directory k)
      else 0) = _
    simp only [mem_rankDonet_rank _ hk, rankDonet_get!_rank _ hk]
  have hsys : ∀ time, EnumeratedNetwork.procedures crypto.ranked
      (EnumeratedNetwork.honestNodes (rankState crypto.directory st).nodes)
      (rankState crypto.directory st).sched.signed time =
      Network.procedures crypto (Network.honestNodes st.nodes)
        st.sched.signed time :=
    procedures_ranked crypto st.nodes st.sched.signed hm.1.2.1
  have hl : rank crypto.directory k <
      (rankState crypto.directory st).nodes.length := by
    simpa [rankState] using rank_lt hk
  have hn : (rankState crypto.directory st).nodes[rank crypto.directory k]! =
      st.nodes k := nodes_ranked_getElem! _ hk
  unfold KeyedAbstractNetwork.InterfaceOkAt AbstractNetwork.InterfaceOkAt
  simp only [ht, hsys, rank?_of_mem hk, Option.some.injEq, forall_eq']
  exact forall_get_iff hl hn (fun n => qprop ast _ evt (qy codec n _))

theorem interfaceOk_ranked (qy : AbstractNetwork.Interface N M Res)
    (crypto : Network.Cryptosystem NN) (codec : Codec.Bytes M)
    (qprop : AS → Runtime.NodeID → Runtime.Event → Res → Prop)
    (st : Network.State N) (hm : Mentions crypto.directory st) (ast : AS) :
    KeyedAbstractNetwork.InterfaceOk qy crypto codec qprop st ast ↔
      AbstractNetwork.InterfaceOk qy crypto.ranked codec qprop
        (rankState crypto.directory st) ast := by
  constructor
  · intro H i evt
    by_cases hi : i < crypto.directory.size
    · have := (interfaceOkAt_ranked qy crypto codec qprop st hm ast
        (keyAt_mem hi) evt).1 (H _ evt)
      rwa [rank_keyAt hi] at this
    · intro h
      exact absurd (by simpa [rankState] using h.1) hi
  · intro H k evt
    by_cases hk : k ∈ crypto.directory.keys
    · exact (interfaceOkAt_ranked qy crypto codec qprop st hm ast hk evt).2
        (H _ evt)
    · intro i hi
      exact absurd (mem_of_rank? hi) hk

end Interface

section Refinement
variable {N C NN AS AT AF P : Type}

open Classical in
theorem anext_eq {M : Type} (crypto : EnumeratedNetwork.Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes M) (handle : Codec.Bytes M → EnumeratedNetwork.Handler N C NN)
    (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (qok : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (st : AbstractNetwork.State N AS)
    (tr : AbstractNetwork.Transition C NN AT) :
    AbstractNetwork.next crypto addr codec handle next qok st tr =
      if qok codec (EnumeratedNetwork.next crypto addr (handle codec) st.base tr.base)
          (next st.abs tr) then
        { base := EnumeratedNetwork.next crypto addr (handle codec) st.base tr.base,
          abs := next st.abs tr }
      else st :=
  rfl

open Classical in
theorem knext_eq {M : Type} (crypto : Network.Cryptosystem NN)
    (codec : Codec.Bytes M)
    (handle : Codec.Bytes M → Network.Handler N C NN)
    (next : AS → AbstractNetwork.Transition C NN AT → AS)
    (qok : Codec.Bytes M → Network.State N → AS → Prop)
    (st : KeyedAbstractNetwork.State N AS)
    (tr : KeyedAbstractNetwork.Transition C NN AT) :
    KeyedAbstractNetwork.next crypto codec handle next qok st tr =
      if qok codec (Network.next crypto (handle codec) st.base tr.base)
          (next st.abs
              { base := tr.base.ranked crypto.directory, abs := tr.abs }) then
        { base := Network.next crypto (handle codec) st.base tr.base,
          abs :=
            next st.abs
            { base := tr.base.ranked crypto.directory, abs := tr.abs } }
      else st :=
  rfl

noncomputable def keyedRefinement (dir : Runtime.Directory)
    (ref : SimpleInductive.Refinement (EnumeratedNetwork.State N)
      (EnumeratedNetwork.Transition C NN) EnumeratedNetwork.Task (AbstractNetwork.State N AS)
      (AbstractNetwork.Transition C NN AT) AF P) :
    SimpleInductive.Refinement (Network.State N)
      (Network.Transition C NN) Network.Task
      (KeyedAbstractNetwork.State N AS)
      (KeyedAbstractNetwork.Transition C NN AT) AF P :=
  { Less := ref.Less,
    st := fun s => { base := s, abs := (ref.st (rankState dir s)).abs },
    tr := fun s t =>
      { base := KeyedNetworkAbstraction.filterTransition dir s t,
        abs := (ref.tr (rankState dir s) (t.ranked dir)).abs },
    measure := fun atask s =>
      ((ref.measure atask (rankState dir s)).1,
        unrankTask dir (ref.measure atask (rankState dir s)).2),
    Invar := fun s => Mentions dir s ∧ ref.Invar (rankState dir s) }

theorem keyed_refines {PP M : Type} (crypto : Network.Cryptosystem NN)
    (codec : Codec.Bytes M) (prog : EnumeratedNetwork.Program PP N C)
    (params : PublicKey → Option PP)
    (handle : Codec.Bytes M → EnumeratedNetwork.Handler N C NN)
    (hh : handle codec = prog.handle) (tspec : Codec.Bytes M →
      SimpleSpec.T AS (AbstractNetwork.Transition C NN AT) AF)
    (pxinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (kxinvar : Codec.Bytes M → Network.State N → AS → Prop)
    (hx : ∀ st a, Mentions crypto.directory st →
      (kxinvar codec st a ↔ pxinvar codec (rankState crypto.directory st) a))
    (pbinit : EnumeratedNetwork.State N → Prop)
    (ref : SimpleInductive.Refinement (EnumeratedNetwork.State N)
      (EnumeratedNetwork.Transition C NN) EnumeratedNetwork.Task (AbstractNetwork.State N AS)
      (AbstractNetwork.Transition C NN AT) AF P)
    (hst : ∀ ps, (ref.st ps).base = ps) (htr : ∀ ps pt, (ref.tr ps pt).base =
        NetworkAbstraction.filterTransition ps pt)
    (h1 : SimpleInductive.Refines ref
      (TerminalSpec.embed (EnumeratedNetwork.spec prog crypto.ranked
        crypto.addresses (Network.Params.ranked crypto.directory params)))
      (AbstractNetwork.spec crypto.ranked crypto.addresses tspec pxinvar
        { Binit := pbinit, handle := handle } codec)) :
    SimpleInductive.Refines (keyedRefinement crypto.directory ref)
      (TerminalSpec.embed (Network.spec prog crypto params))
      (KeyedAbstractNetwork.spec crypto tspec kxinvar
        { Binit := (Network.spec prog crypto params).Init,
          handle := handle } codec) := by
  have est : ∀ ps, ref.st ps = { base := ps, abs := (ref.st ps).abs } := by
    intro ps
    have := hst ps
    cases h : ref.st ps
    rw [h] at this
    simp only at this
    rw [this]
  have etr : ∀ ps pt, ref.tr ps pt =
      { base := NetworkAbstraction.filterTransition ps pt,
        abs := (ref.tr ps pt).abs } := by
    intro ps pt
    have := htr ps pt
    cases h : ref.tr ps pt
    rw [h] at this
    simp only at this
    rw [this]
  refine ⟨h1.1, ?_, ?_, ?_⟩
  ·
    intro s hinit
    have hm := mentions_init prog.init crypto params s hinit
    have hp := rankState_init prog.init crypto params s hinit
    obtain ⟨hI, hA⟩ := h1.2.1 _ hp
    rw [est] at hA
    exact ⟨⟨hm, hI⟩, hinit, hA.2.1, (hx _ _ hm).2 hA.2.2⟩
  ·
    rintro s t ⟨hm, hI⟩
    have hm' := mentions_next crypto prog.handle s t hm
    have hr := rankState_nextState crypto prog.handle s t hm
    obtain ⟨hI', hstep⟩ := h1.2.2.1 (rankState crypto.directory s)
      (t.ranked crypto.directory) hI
    change ref.Invar (EnumeratedNetwork.nextState _ _ _ _ _) at hI'
    change ref.st (EnumeratedNetwork.nextState _ _ _ _ _) = _ at hstep
    rw [← hr] at hI' hstep
    refine ⟨⟨hm', hI'⟩, ?_⟩
    change ({ base := Network.nextState crypto prog.handle s t,
              abs := (ref.st (rankState crypto.directory
                (Network.nextState crypto prog.handle s t))).abs } :
        KeyedAbstractNetwork.State N AS) = _
    rw [est (rankState crypto.directory s), etr] at hstep
    have hf := filterTransition_ranked crypto.directory s t
    have hkn : Network.next crypto (handle codec) s
        (KeyedNetworkAbstraction.filterTransition crypto.directory s t) =
        Network.nextState crypto prog.handle s t := by
      rw [hh]; exact nextState_filterTransition crypto prog.handle s t
    have hpn : EnumeratedNetwork.next crypto.ranked crypto.addresses (handle codec)
        (rankState crypto.directory s)
        (NetworkAbstraction.filterTransition (rankState crypto.directory s)
          (t.ranked crypto.directory)) =
        rankState crypto.directory
          (Network.nextState crypto prog.handle s t) := by
      rw [← hf, ← hkn]
      exact (rankState_nextState crypto (handle codec) s _ hm).symm
    dsimp only [AbstractNetwork.spec] at hstep
    rw [anext_eq] at hstep
    simp only [hpn] at hstep
    dsimp only [KeyedAbstractNetwork.spec, keyedRefinement]
    rw [knext_eq]
    simp only [hf, hkn]
    split at hstep <;> rename_i hq <;> split <;> rename_i hq'
    all_goals rw [hpn] at hq; rw [hkn, hf] at hq'
    · rw [hstep]
    · exact absurd ((hx _ _ hm').2 hq) hq'
    · exact absurd ((hx _ _ hm').1 hq') hq
    · have hb := congrArg AbstractNetwork.State.base hstep
      rw [hst] at hb
      have hs := rankState_inj hm' hm hb
      rw [hstep, hs]
  ·
    rintro atask s t ⟨hm, hI⟩
    have hr := rankState_nextState crypto prog.handle s t hm
    have h := h1.2.2.2 atask (rankState crypto.directory s)
      (t.ranked crypto.directory) hI
    change _ ∨ ref.Less (ref.measure atask (EnumeratedNetwork.nextState _ _ _ _ _)).1 _ ∨
      (_ ∧ _ = (ref.measure atask (EnumeratedNetwork.nextState _ _ _ _ _)).1 ∧
        _ = (ref.measure atask (EnumeratedNetwork.nextState _ _ _ _ _)).2) at h
    rw [← hr] at h
    rcases h with h | h | ⟨hnf, he1, he2⟩
    · left
      rw [etr] at h
      simp only [AbstractNetwork.spec, AbstractNetwork.Fair] at h
      show (tspec codec).Fair atask (ref.st (rankState crypto.directory s)).abs
        { base := (KeyedNetworkAbstraction.filterTransition
            crypto.directory s t).ranked crypto.directory,
          abs := (ref.tr (rankState crypto.directory s)
              (t.ranked crypto.directory)).abs }
      rw [filterTransition_ranked]
      exact h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨fun hf => hnf ?_, he1, by
        change unrankTask _ _ = unrankTask _ _
        rw [he2]; rfl⟩)
      exact terminalFair_unrank crypto s hm _ t hf

end Refinement

end RankView
