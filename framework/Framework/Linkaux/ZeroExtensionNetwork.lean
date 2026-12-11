import Framework.Linkaux.ZeroExtensionSpec
import Framework.Netop.JoinNetworkImplementation
import Framework.Pbftaux.Spec.JoinNetwork2

open Runtime (NodeID Time PublicKey)
open EnumeratedNetwork (Cryptosystem Envelope MessageEvent Schedule Buffer
  LazySignature)
open ZeroExtensionRanks

namespace ZeroExtensionNetwork

section defs
variable (d : Runtime.Members) (dA : Runtime.Directory)

def projNodes {N : Type} (nodes : List (Option (ZeroExtensionProgram.Node N))) :
    List (Option N) :=
  List.ofFn (n := dA.size) fun i =>
    match nodes[toFull d dA i]? with
    | some (some (some (_, n))) => some n
    | _ => none

def projEvent (e : MessageEvent) : MessageEvent :=
  { created := e.created, dest := (toMember d dA e.dest).getD 0,
    src := srcOf d dA e.src, msg := e.msg, sigs := e.sigs }

def projPending (p : Finset MessageEvent) : Finset MessageEvent :=
  (p.filter fun e => (toMember d dA e.dest).isSome).image (projEvent d dA)

def projEnvelope (e : Envelope) : Envelope :=
  { src := (toMember d dA e.src).getD 0, msg := e.msg }

def projSigned (s : Finset Envelope) : Finset Envelope :=
  (s.filter fun e => (toMember d dA e.src).isSome).image (projEnvelope d dA)

def projDonet (m : Dafny.Map Nat Time) : Dafny.Map Nat Time :=
  (Dafny.Map.ofFn dA.size fun i => m.get! (toFull d dA i)).filter
    fun i => decide (toFull d dA i ∈ m)

def projSched (s : Schedule) : Schedule :=
  { stable := s.stable, delay := s.delay, time := s.time,
    signed := projSigned d dA s.signed, pendingm := projPending d dA s.pendingm,
    donet := projDonet d dA s.donet }

def projState {N : Type}
  (st : EnumeratedNetwork.State (ZeroExtensionProgram.Node N)) :
    EnumeratedNetwork.State N :=
  { sched := projSched d dA st.sched, nodes := projNodes d dA st.nodes }

def NodesOk {N : Type}
  (nodes : List (Option (ZeroExtensionProgram.Node N))) : Prop :=
  nodes.length = d.size ∧
  ∀ j (x : ZeroExtensionProgram.Node N), nodes[j]? = some (some x) →
    match x with
    | some (dd, _) => dd = dA ∧ (toMember d dA j).isSome
    | none => toMember d dA j = none

noncomputable def projTr {N C NN : Type}
    (st : EnumeratedNetwork.State (ZeroExtensionProgram.Node N))
    (tr : EnumeratedNetwork.Transition C NN) :
    EnumeratedNetwork.Transition C NN :=
  ZeroExtensionSpec.projBase d dA (NetworkAbstraction.filterTransition st tr)

def liftTask (t : EnumeratedNetwork.Task) : EnumeratedNetwork.Task :=
  match t with
  | .stabilizeF => .stabilizeF
  | .tickF => .tickF
  | .timeoutF i => .timeoutF (toFull d dA i)
  | .messageF e =>
    .messageF (MessageEvent.mk e.created (toFull d dA e.dest)
      (srcBack d dA e.src) e.msg e.sigs)

end defs

section
variable {d : Runtime.Members} {dA : Runtime.Directory}

theorem projNodes_getElem? {N : Type}
    (nodes : List (Option (ZeroExtensionProgram.Node N)))
    (i : Nat) : (projNodes d dA nodes)[i]? =
      if i < dA.size then
        some (match nodes[toFull d dA i]? with
          | some (some (some (_, n))) => some n
          | _ => none)
      else none := by
  unfold projNodes
  split_ifs with h <;> simp [h]

@[simp] theorem projNodes_length {N : Type}
    (nodes : List (Option (ZeroExtensionProgram.Node N))) :
    (projNodes d dA nodes).length = dA.size := by
  simp [projNodes]

theorem getElem!_eq {T : Type} (l : List (Option T)) (i : Nat) :
    l[i]! = (l[i]?).getD none := by
  rw [List.getElem!_eq_getElem?_getD]
  rfl

theorem honest_iff {T : Type} (l : List (Option T)) (i : Nat) :
    (i < (EnumeratedNetwork.honestNodes l).length ∧
      (EnumeratedNetwork.honestNodes l)[i]! = true) ↔
    ∃ x, l[i]? = some (some x) := by
  simp only [EnumeratedNetwork.honestNodes, List.length_map]
  by_cases h : i < l.length
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h]
    rcases l[i] with _ | x <;> simp [h]
  · simp [h]

theorem projNodes_some_iff (hs : Sub dA d) {N : Type}
    {nodes : List (Option (ZeroExtensionProgram.Node N))}
      (hn : NodesOk d dA nodes)
    {i : Nat} (hi : i < dA.size) :
    (∃ x, (projNodes d dA nodes)[i]? = some (some x)) ↔
      ∃ x, nodes[toFull d dA i]? = some (some x) := by
  rw [projNodes_getElem?, ite_eq_left hi]
  have hv := toMember_toFull hs hi
  constructor
  · rintro ⟨x, hx⟩
    split at hx
    · rename_i a b heq; exact ⟨_, heq⟩
    · cases hx
  · rintro ⟨x, hx⟩
    have := hn.2 _ _ hx
    rcases x with _ | ⟨dd, n⟩
    · simp only at this; rw [hv] at this; cases this
    · exact ⟨n, by simp [hx]⟩

theorem projNodes_get_some (hs : Sub dA d) {N : Type}
    {nodes : List (Option (ZeroExtensionProgram.Node N))} {i : Nat}
      (hi : i < dA.size)
    {n : N} {dd : Runtime.Directory}
    (h : nodes[toFull d dA i]? = some (some (some (dd, n)))) :
    (projNodes d dA nodes)[i]? = some (some n) := by
  rw [projNodes_getElem?, ite_eq_left hi, h]

theorem projNodes_set (hs : Sub dA d) {N : Type}
    (nodes : List (Option (ZeroExtensionProgram.Node N))) {i : Nat}
      (hi : i < dA.size)
    (hl : toFull d dA i < nodes.length) (dd : Runtime.Directory) (n : N) :
    projNodes d dA (nodes.set (toFull d dA i) (some (some (dd, n)))) =
      (projNodes d dA nodes).set i (some n) := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_set, projNodes_getElem?, projNodes_getElem?,
    projNodes_length, List.getElem?_set]
  by_cases hk : k < dA.size
  · by_cases hki : i = k
    · subst hki
      simp [hl, hi]
    · have hne : toFull d dA i ≠ toFull d dA k :=
        fun he => hki (toFull_inj hs hi hk he)
      simp [hki, hne, hk]
  · have hne : i ≠ k := fun he => hk (he ▸ hi)
    simp [hk, hne]

theorem mem_projSigned (hs : Sub dA d) (s : Finset Envelope) {i : Nat}
    (hi : i < dA.size) (m : EnumeratedNetwork.Message) :
    Envelope.mk i m ∈ projSigned d dA s ↔
      Envelope.mk (toFull d dA i) m ∈ s := by
  unfold projSigned projEnvelope
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hsome⟩, heq⟩
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp hsome
    simp only [hi', Option.getD_some, Envelope.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨-, -, hf⟩ := toMember_some hi'
    rw [hf]
    exact he
  · intro he
    refine ⟨_, ⟨he, by simp [toMember_toFull hs hi]⟩, ?_⟩
    simp [toMember_toFull hs hi]

theorem verify_proj {NN N : Type} (crypto : Cryptosystem NN)
    (hd : crypto.members = d) (hs : Sub dA d)
    {nodes : List (Option (ZeroExtensionProgram.Node N))}
      (hn : NodesOk d dA nodes)
    (s : Finset Envelope) : ZeroExtensionProgram.filterVerify dA.keys
        (EnumeratedNetwork.verifyKey crypto
          (EnumeratedNetwork.honestNodes nodes) s) =
      EnumeratedNetwork.verifyKey (memberCrypto crypto dA)
        (EnumeratedNetwork.honestNodes (projNodes d dA nodes))
        (projSigned d dA s) := by
  refine (verifyKey_memberCrypto crypto (memberCrypto crypto dA) dA.keys _ _ _ _
    (subset_refl _) ?_ ?_).symm
  · intro k hk i j hi hj
    simp only [memberCrypto] at hi
    have hil : i < dA.size := rank?_lt hi
    have hka : RankView.keyAt dA i = k := by
      simp [RankView.keyAt, Runtime.Members.key?_rank? hi]
    have hfj : toFull d dA i = j := by
      rw [hd] at hj
      simp only [toFull, hka]
      exact RankView.rank_of_rank? hj
    subst hfj
    refine ⟨fun m n => ?_, ?_, fun m => mem_projSigned hs s hil m⟩
    · simp [memberCrypto, hd, srcBack_lt hil]
    · rw [honest_iff, honest_iff]
      exact projNodes_some_iff hs hn hil
  · intro k i hi hk
    simp only [memberCrypto] at hi
    have hm := RankView.mem_of_rank? hi
    exact absurd ⟨hm, hd ▸ hs.1 hm⟩ hk

theorem projDonet_get? (m : Dafny.Map Nat Time) (i : Nat) :
    (projDonet d dA m).get? i =
      if i < dA.size ∧ toFull d dA i ∈ m then some (m.get! (toFull d dA i))
      else none := by
  unfold projDonet
  rw [Dafny.Map.get?_filter, Dafny.Map.get?_ofFn]
  by_cases h1 : i < dA.size <;> by_cases h2 : toFull d dA i ∈ m <;>
    simp [h1, h2]

theorem mem_projDonet (m : Dafny.Map Nat Time) (i : Nat) :
    i ∈ projDonet d dA m ↔ i < dA.size ∧ toFull d dA i ∈ m := by
  rw [Dafny.Map.mem_iff_get?_isSome, projDonet_get?]
  split <;> simp_all

theorem projDonet_get! (m : Dafny.Map Nat Time) {i : Nat} (hi : i < dA.size) :
    (projDonet d dA m).get! i = m.get! (toFull d dA i) := by
  unfold Dafny.Map.get!
  rw [projDonet_get?]
  by_cases h2 : toFull d dA i ∈ m
  · simp [hi, h2]; rfl
  · have : m.get? (toFull d dA i) = none :=
        (Dafny.Map.get?_eq_none_iff _ _).2 h2
    simp [h2, this]

theorem time_proj (m : Dafny.Map Nat Time) {i : Nat} (hi : i < dA.size) :
    (if toFull d dA i ∈ m then m.get! (toFull d dA i) else 0) =
      (if i ∈ projDonet d dA m then (projDonet d dA m).get! i else 0) := by
  simp only [mem_projDonet, hi, true_and, projDonet_get! m hi]

theorem procedures_proj {NN N : Type} (crypto : Cryptosystem NN)
    (hd : crypto.members = d) (hs : Sub dA d)
    {nodes : List (Option (ZeroExtensionProgram.Node N))}
      (hn : NodesOk d dA nodes)
    (s : Finset Envelope) (t : Time) :
    ZeroExtensionProgram.filterSys dA.keys (EnumeratedNetwork.procedures crypto
        (EnumeratedNetwork.honestNodes nodes) s t) =
      EnumeratedNetwork.procedures (memberCrypto crypto dA)
        (EnumeratedNetwork.honestNodes (projNodes d dA nodes))
        (projSigned d dA s) t := by
  simp only [ZeroExtensionProgram.filterSys, EnumeratedNetwork.procedures,
    verify_proj crypto hd hs hn s, memberCrypto_hash]

theorem projSigned_signedFilter {M : Type} (codec : Codec.Bytes M)
    (s : Finset Envelope) :
    projSigned d dA (NetworkAbstraction.signedFilter codec s) =
      NetworkAbstraction.signedFilter codec (projSigned d dA s) := by
  simp only [NetworkAbstraction.signedFilter_eq, projSigned]
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, projEnvelope]
  constructor
  · rintro ⟨e', ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨⟨e', ⟨h1, h3⟩, rfl⟩, h2⟩
  · rintro ⟨⟨e', ⟨h1, h3⟩, rfl⟩, h2⟩
    exact ⟨e', ⟨⟨h1, h2⟩, h3⟩, rfl⟩

theorem projEvent_inj {e e' : MessageEvent} (h : (toMember d dA e.dest).isSome)
    (h' : (toMember d dA e'.dest).isSome)
    (he : projEvent d dA e = projEvent d dA e') : e = e' := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp h'
  simp only [projEvent, hi, hi', Option.getD_some, MessageEvent.mk.injEq] at he
  obtain ⟨h1, rfl, h3, h4, h5⟩ := he
  have hd : e.dest = e'.dest := by
    rw [← (toMember_some hi).2.2, ← (toMember_some hi').2.2]
  have hsrc := srcOf_inj h3
  cases e; cases e'
  simp_all

theorem projPending_sdiff_member (p : Finset MessageEvent) {e : MessageEvent}
    (h : (toMember d dA e.dest).isSome) :
    projPending d dA (p \ {e}) = projPending d dA p \ {projEvent d dA e} := by
  ext x
  simp only [projPending, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨y, ⟨⟨hy, hne⟩, hsy⟩, rfl⟩
    exact ⟨⟨y, ⟨hy, hsy⟩, rfl⟩, fun he => hne (projEvent_inj hsy h he)⟩
  · rintro ⟨⟨y, ⟨hy, hsy⟩, rfl⟩, hne⟩
    exact ⟨y, ⟨⟨hy, fun he => hne (he ▸ rfl)⟩, hsy⟩, rfl⟩

theorem projPending_sdiff_other (p : Finset MessageEvent) {e : MessageEvent}
    (h : toMember d dA e.dest = none) :
    projPending d dA (p \ {e}) = projPending d dA p := by
  ext x
  simp only [projPending, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨y, ⟨⟨hy, -⟩, hsy⟩, rfl⟩
    exact ⟨y, ⟨hy, hsy⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hsy⟩, rfl⟩
    refine ⟨y, ⟨⟨hy, ?_⟩, hsy⟩, rfl⟩
    rintro rfl
    rw [h] at hsy
    cases hsy

theorem projDonet_insert_member (hs : Sub dA d) (m : Dafny.Map Nat Time)
    {i : Nat} (hi : i < dA.size) (t : Time) :
    projDonet d dA (m.insert (toFull d dA i) t) =
      (projDonet d dA m).insert i t := by
  ext k
  rw [projDonet_get?, Dafny.Map.get?_insert_eq, projDonet_get?]
  by_cases hk : k = i
  · subst hk
    simp [hi, Dafny.Map.get!, Dafny.Map.get?_insert]
  · simp only [hk, ite_false]
    by_cases hkl : k < dA.size
    · have hne : toFull d dA k ≠ toFull d dA i :=
        fun he => hk (toFull_inj hs hkl hi he)
      simp only [hkl, true_and, Dafny.Map.mem_insert, hne, false_or]
      split_ifs <;>
          simp [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne]
    · simp [hkl]

theorem projDonet_insert_other (hs : Sub dA d) (m : Dafny.Map Nat Time)
    {j : Nat} (hj : toMember d dA j = none) (t : Time) :
    projDonet d dA (m.insert j t) = projDonet d dA m := by
  ext k
  rw [projDonet_get?, projDonet_get?]
  by_cases hkl : k < dA.size
  · have hne : toFull d dA k ≠ j := by
      intro he
      rw [← he, toMember_toFull hs hkl] at hj
      cases hj
    simp only [hkl, true_and, Dafny.Map.mem_insert, hne, false_or]
    split_ifs <;> simp [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne]
  · simp [hkl]

theorem schedHandle_proj_member (hs : Sub dA d) {C NN : Type} (s : Schedule)
    {dest i : Nat} (hv : toMember d dA dest = some i) (ctx : C)
    (l : EnumeratedNetwork.LocalTransition NN) :
    projSched d dA (EnumeratedNetwork.schedHandle s (.local_ dest ctx l)) =
      EnumeratedNetwork.schedHandle (projSched d dA s)
        (.local_ i ctx (ZeroExtensionSpec.projLocal d dA l)) := by
  obtain ⟨hi, -, hf⟩ := toMember_some hv
  subst hf
  rcases l with _ | t | ⟨c, src, msg, ps⟩
  · rfl
  · simp only [EnumeratedNetwork.schedHandle, ZeroExtensionSpec.projLocal,
    projSched]
    by_cases h1 : t ≤ s.time
    · simp only [h1, ite_true, mem_projDonet, hi, true_and, projDonet_get! _ hi]
      split_ifs <;> simp [projDonet_insert_member hs _ hi]
    · simp [h1]
  · have hm : (toMember d dA (MessageEvent.mk c (toFull d dA i) src msg
        (EnumeratedNetwork.presigsMessages ps)).dest).isSome := by simp [hv]
    simp only [EnumeratedNetwork.schedHandle, ZeroExtensionSpec.projLocal,
      projSched,
      projPending_sdiff_member _ hm]
    simp [projEvent, hv]

theorem schedHandle_proj_other (hs : Sub dA d) {C NN : Type} (s : Schedule)
    {dest : Nat} (hv : toMember d dA dest = none) (ctx : C)
    (l : EnumeratedNetwork.LocalTransition NN) :
    projSched d dA (EnumeratedNetwork.schedHandle s (.local_ dest ctx l)) =
      projSched d dA s := by
  rcases l with _ | t | ⟨c, src, msg, ps⟩
  · rfl
  · simp only [EnumeratedNetwork.schedHandle]
    split_ifs <;> simp [projSched, projDonet_insert_other hs _ hv]
  · have hm : toMember d dA (MessageEvent.mk c dest src msg
        (EnumeratedNetwork.presigsMessages ps)).dest = none := hv
    simp only [EnumeratedNetwork.schedHandle, projSched,
      projPending_sdiff_other _ hm]

theorem mem_sealMessages (buf : Buffer) (src : Nat) (e : Envelope) :
    e ∈ EnumeratedNetwork.sealMessages buf src ↔
      e.src = src ∧ ∃ tx ∈ buf, ∃ k, k < tx.sigs.length ∧
        tx.sigs[k]! = e.msg := by
  unfold EnumeratedNetwork.sealMessages
  simp only [Finset.mem_biUnion, Dafny.Set.mem_ofFn]
  constructor
  · rintro ⟨tx, htx, k, hk, rfl⟩
    exact ⟨rfl, tx, htx, k, hk, rfl⟩
  · rintro ⟨hsrc, tx, htx, k, hk, hm⟩
    refine ⟨tx, htx, k, hk, ?_⟩
    cases e
    simp_all

theorem projSigned_seal (hs : Sub dA d) (buf : Buffer) {i : Nat}
    (hi : i < dA.size) :
    projSigned d dA (EnumeratedNetwork.sealMessages buf (toFull d dA i)) =
      EnumeratedNetwork.sealMessages buf i := by
  ext e
  simp only [projSigned, Finset.mem_image, Finset.mem_filter, mem_sealMessages,
    projEnvelope]
  constructor
  · rintro ⟨e', ⟨⟨hsrc, hx⟩, -⟩, rfl⟩
    refine ⟨?_, hx⟩
    simp [hsrc, toMember_toFull hs hi]
  · rintro ⟨hsrc, hx⟩
    refine
        ⟨⟨toFull d dA i, e.msg⟩, ⟨⟨rfl, hx⟩, by simp [toMember_toFull hs hi]⟩,
          ?_⟩
    cases e
    simp_all [toMember_toFull hs hi]

theorem projSigned_union (s1 s2 : Finset Envelope) :
    projSigned d dA (s1 ∪ s2) = projSigned d dA s1 ∪ projSigned d dA s2 := by
  simp [projSigned, Finset.filter_union, Finset.image_union]

theorem projPending_union (p1 p2 : Finset MessageEvent) :
    projPending d dA (p1 ∪ p2) = projPending d dA p1 ∪ projPending d dA p2 := by
  simp [projPending, Finset.filter_union, Finset.image_union]

theorem projPending_transmit {NN : Type} (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (hd : crypto.members = d) (hs : Sub dA d) (ha : AddrSub dA (crypto.directory addr))
    (buf : Buffer) {i : Nat}
    (hi : i < dA.size) (t : Nat) : projPending d dA
        (EnumeratedNetwork.transmitMessages crypto addr buf (toFull d dA i) t) =
      EnumeratedNetwork.transmitMessages (memberCrypto crypto dA)
        (memberCryptoAddr crypto dA) buf i t := by
  subst hd
  ext e
  simp only [projPending, Finset.mem_image, Finset.mem_filter,
    EnumeratedNetwork.mem_transmitMessages, memberCrypto_directory_memberCryptoAddr,
    memberCrypto_members]
  constructor
  · rintro ⟨e', ⟨⟨tx, htx, dest, hdest, rfl⟩, hsome⟩, rfl⟩
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨tx, htx, i', ?_, ?_⟩
    · rw [resolve_member ha, Cryptosystem.directory_toMembers]
      simp only [hdest, Option.bind_some]
      exact hi'
    · simp [projEvent, hi', srcOf_toFull hs hi]
  · rintro ⟨tx, htx, i', hres, rfl⟩
    rw [resolve_member ha, Cryptosystem.directory_toMembers] at hres
    match hr : ((crypto.directory addr).keyOfAddress? tx.dest).bind
        crypto.members.rank? with
    | none => rw [hr] at hres; cases hres
    | some j =>
      rw [hr] at hres
      simp only [Option.bind_some] at hres
      refine ⟨_, ⟨⟨tx, htx, j, hr, rfl⟩, by simp [hres]⟩, ?_⟩
      simp [projEvent, hres, srcOf_toFull hs hi]

theorem schedTransmit_proj {NN : Type} (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (hd : crypto.members = d) (hs : Sub dA d) (ha : AddrSub dA (crypto.directory addr))
    (s : Schedule) (buf : Buffer)
    {i : Nat} (hi : i < dA.size) : projSched d dA
      (EnumeratedNetwork.schedTransmit crypto addr s buf (toFull d dA i)) =
      EnumeratedNetwork.schedTransmit (memberCrypto crypto dA)
        (memberCryptoAddr crypto dA) (projSched d dA s)
        buf i := by
  unfold EnumeratedNetwork.schedTransmit
  by_cases hst : s.stable = true
  · simp only [hst, ite_true, projSched, projSigned_union,
      projSigned_seal hs _ hi,
      projPending_union, projPending_transmit crypto hd hs ha _ hi]
  · simp [hst, projSched, projSigned_union, projSigned_seal hs _ hi]

theorem schedTransmit_empty {NN : Type}
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (s : Schedule)
    (j : Nat) : EnumeratedNetwork.schedTransmit crypto addr s ∅ j = s := by
  unfold EnumeratedNetwork.schedTransmit EnumeratedNetwork.sealMessages
    EnumeratedNetwork.transmitMessages
  split <;> simp

theorem tickOk_proj (hs : Sub dA d) (s : Schedule)
    (h : EnumeratedNetwork.TickOk s d.size) :
    EnumeratedNetwork.TickOk (projSched d dA s) dA.size := by
  obtain ⟨hm, ht⟩ := h
  refine ⟨?_, ?_⟩
  · rintro e ⟨he, hl⟩
    simp only [projSched, projPending, Finset.mem_image, Finset.mem_filter]
        at he
    obtain ⟨e', ⟨he', hsome⟩, rfl⟩ := he
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp hsome
    exact hm e' ⟨he', (toMember_some hi').2.1⟩
  · rintro k ⟨hst, hk⟩
    obtain ⟨h1, h2⟩ := ht (toFull d dA k) ⟨hst, toFull_lt hs hk⟩
    simp only [projSched]
    exact
        ⟨(mem_projDonet _ _).2 ⟨hk, h1⟩, by rw [projDonet_get! _ hk]; exact h2⟩

theorem transitionEvent_proj {NN C : Type} (crypto : Cryptosystem NN)
    (hd : crypto.members = d) {dest i : Nat}
    (hv : toMember d dA dest = some i) (ctx : C)
    (l : EnumeratedNetwork.LocalTransition NN) :
    EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) =
      EnumeratedNetwork.transitionEvent (memberCrypto crypto dA)
        (.local_ i ctx (ZeroExtensionSpec.projLocal d dA l)) := by
  rcases l with _ | t | ⟨c, src, msg, ps⟩
  · rfl
  · rfl
  · simp only [EnumeratedNetwork.transitionEvent, ZeroExtensionSpec.projLocal,
      EnumeratedNetwork.signMessages, memberCrypto,
      hd, srcBack_srcOf]

theorem transitionEvent_projAt {NN C : Type} (crypto : Cryptosystem NN)
    {dest i : Nat} (hv : toMember d dA dest = some i) (ctx : C)
    (l : EnumeratedNetwork.LocalTransition NN) :
    EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) =
      EnumeratedNetwork.transitionEvent (memberCryptoAt d crypto dA)
        (.local_ i ctx (ZeroExtensionSpec.projLocal d dA l)) := by
  rcases l with _ | t | ⟨c, src, msg, ps⟩
  · rfl
  · rfl
  · simp only [EnumeratedNetwork.transitionEvent, ZeroExtensionSpec.projLocal,
      EnumeratedNetwork.signMessages, memberCryptoAt, srcBack_srcOf]

theorem nodesOk_set_member {N : Type}
    {nodes : List (Option (ZeroExtensionProgram.Node N))}
    (hn : NodesOk d dA nodes) {j : Nat} (hj : (toMember d dA j).isSome)
      (n : N) :
    NodesOk d dA (nodes.set j (some (some (dA, n)))) := by
  refine ⟨by simp [hn.1], fun k x hx => ?_⟩
  rw [List.getElem?_set] at hx
  split_ifs at hx with h
  · obtain ⟨rfl, -⟩ := h
    simp only [Option.some.injEq] at hx
    subst hx
    exact ⟨rfl, hj⟩
  · exact hn.2 k x hx

theorem nextState_not_ok_local {N C NN : Type} (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (h : EnumeratedNetwork.Handler N C NN) (st : EnumeratedNetwork.State N)
    (dest : Nat) (ctx : C) (l : EnumeratedNetwork.LocalTransition NN)
    (hn : ¬ EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)) :
    EnumeratedNetwork.nextState crypto addr h st (.local_ dest ctx l) =
      { st with
        sched :=
            EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l) } := by
  simp only [EnumeratedNetwork.nextState, hn, not_false_eq_true, dite_true]
  rcases l <;> rfl

theorem step_proj {N M C NN : Type} (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (hd : crypto.members = d) (hs : Sub dA d) (ha : AddrSub dA (crypto.directory addr))
    (handle : Codec.Bytes M → Runtime.Handler N Buffer C LazySignature)
    (codec : Codec.Bytes M)
      (cst : EnumeratedNetwork.State (ZeroExtensionProgram.Node N))
    (hn : NodesOk d dA cst.nodes) (ctr : EnumeratedNetwork.Transition C NN) :
    let cst' := EnumeratedNetwork.nextState crypto
      addr (ZeroExtensionProgram.handle handle codec) cst ctr
    NodesOk d dA cst'.nodes ∧
    projState d dA cst' =
      EnumeratedNetwork.nextState (memberCrypto crypto dA) (memberCryptoAddr crypto dA) (handle codec)
        (projState d dA cst) (projTr d dA cst ctr) := by
  intro cst'
  have hlen : cst.nodes.length = d.size := hn.1
  rcases ctr with g | ⟨dest, ctx, l⟩
  ·
    rcases g with _ | _ | _
    · have e1 : projTr d dA cst
          (.global .stabilize : EnumeratedNetwork.Transition C NN) =
          .global .stabilize := by
        simp [projTr, NetworkAbstraction.filterTransition,
          ZeroExtensionSpec.projBase]
      simp only [cst', e1, JoinNetworkImplementation.nextState_stabilize]
      exact ⟨hn, rfl⟩
    · by_cases ht : EnumeratedNetwork.TickOk cst.sched cst.nodes.length
      · have e1 : projTr d dA cst
            (.global .tick : EnumeratedNetwork.Transition C NN) =
            .global .tick := by
          simp [projTr, NetworkAbstraction.filterTransition, ht,
              ZeroExtensionSpec.projBase]
        have ht' : EnumeratedNetwork.TickOk (projState d dA cst).sched
            (projState d dA cst).nodes.length := by
          simp only [projState, projNodes_length]
          exact tickOk_proj hs _ (hlen ▸ ht)
        simp
          only [cst', e1, JoinNetworkImplementation.nextState_tick_ok _ _ _ _ ht,
          JoinNetworkImplementation.nextState_tick_ok _ _ _ _ ht']
        exact ⟨hn, rfl⟩
      · have e1 : projTr d dA cst
            (.global .tick : EnumeratedNetwork.Transition C NN) =
            .global .noop := by
          simp [projTr, NetworkAbstraction.filterTransition, ht,
              ZeroExtensionSpec.projBase]
        simp
          only [cst', e1, JoinNetworkImplementation.nextState_tick_nok _ _ _ _ ht,
          JoinNetworkImplementation.nextState_noop]
        exact ⟨hn, by trivial⟩
    · have e1 :
          projTr d dA cst (.global .noop : EnumeratedNetwork.Transition C NN) =
          .global .noop := by
        simp [projTr, NetworkAbstraction.filterTransition,
          ZeroExtensionSpec.projBase]
      simp only [cst', e1, JoinNetworkImplementation.nextState_noop]
      exact ⟨hn, by trivial⟩
  ·
    have hf : NetworkAbstraction.filterTransition cst
        (.local_ dest ctx l : EnumeratedNetwork.Transition C NN) =
        .local_ dest ctx l := by
      simp [NetworkAbstraction.filterTransition]
    match hv : toMember d dA dest with
    | some i =>
      obtain ⟨hi, hdl, hfi⟩ := toMember_some hv
      have e1 : projTr d dA cst (.local_ dest ctx l) =
          .local_ i ctx (ZeroExtensionSpec.projLocal d dA l) := by
        simp [projTr, hf, ZeroExtensionSpec.projBase, hv]
      rw [e1]
      have hok_iff : EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l) ↔
          EnumeratedNetwork.TransitionOk (projState d dA cst)
            (.local_ i ctx (ZeroExtensionSpec.projLocal d dA l)) := by
        simp only [EnumeratedNetwork.TransitionOk, projState, projNodes_length,
          getElem!_eq]
        have hsome : ((cst.nodes[dest]?).getD none).isSome = true ↔
            (((projNodes d dA cst.nodes)[i]?).getD none).isSome = true := by
          have := projNodes_some_iff hs hn hi
          rw [hfi] at this
          constructor
          · intro h
            obtain ⟨x, hx⟩ : ∃ x, cst.nodes[dest]? = some (some x) := by
              rcases h' : cst.nodes[dest]? with _ | _ | x <;> simp_all
            obtain ⟨y, hy⟩ := this.2 ⟨x, hx⟩
            simp [hy]
          · intro h
            obtain ⟨y, hy⟩ : ∃ y, (projNodes d dA cst.nodes)[i]? =
                some (some y) := by
              rcases h' :
                  (projNodes d dA cst.nodes)[i]? with _ | _ | y <;> simp_all
            obtain ⟨x, hx⟩ := this.1 ⟨y, hy⟩
            simp [hx]
        rcases l with _ | t | _ <;>
          simp only [ZeroExtensionSpec.projLocal, projSched] <;>
          exact ⟨fun ⟨_, b, c⟩ => ⟨hi, hsome.1 b, c⟩,
            fun ⟨_, b, c⟩ => ⟨hlen ▸ hdl, hsome.2 b, c⟩⟩
      by_cases hok : EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l)
      · have hok' := hok_iff.1 hok
        obtain ⟨x, hx⟩ : ∃ x, cst.nodes[dest]? = some (some x) := by
          have := hok.2.1
          rw [getElem!_eq] at this
          rcases h' : cst.nodes[dest]? with _ | _ | x <;> simp_all
        have hx' := hn.2 _ _ hx
        rcases x with _ | ⟨dd, n⟩
        · simp only at hx'; rw [hv] at hx'; cases hx'
        obtain ⟨hdd, -⟩ := hx'
        rw [hdd] at hx
        have hnb : cst.nodes[dest]! = some (some (dA, n)) := by
          rw [getElem!_eq, hx]; rfl
        have hpn : (projState d dA cst).nodes[i]! = some n := by
          rw [getElem!_eq]
          simp only [projState]
          rw [projNodes_get_some hs hi (hfi ▸ hx)]
          rfl
        simp only [cst']
        rw [JoinNetwork2Implementation.nextState_local_ok _ _ _ _ _ _ _ hok _ hnb,
          JoinNetwork2Implementation.nextState_local_ok _ _ _ _ _ _ _ hok' _ hpn]
        have hin :
            { JoinNetwork2Implementation.localInput crypto cst dest ctx l with
            sys := ZeroExtensionProgram.filterSys dA.keys
              (JoinNetwork2Implementation.localInput crypto cst
                  dest ctx l).sys } =
            JoinNetwork2Implementation.localInput (memberCrypto crypto dA)
              (projState d dA cst) i ctx
                (ZeroExtensionSpec.projLocal d dA l) := by
          simp only [JoinNetwork2Implementation.localInput]
          rw
            [transitionEvent_proj crypto hd hv, procedures_proj crypto hd hs hn,
            ← hfi, time_proj _ hi]
          rfl
        simp only [ZeroExtensionProgram.handle, hin]
        refine ⟨nodesOk_set_member hn (by simp [hv]) _, ?_⟩
        simp only [projState]
        rw [← hfi, projNodes_set hs _ hi (hfi ▸ hlen ▸ hdl),
          schedTransmit_proj crypto hd hs ha _ _ hi,
          hfi, schedHandle_proj_member hs _ hv]
      · have hnok' := fun h => hok (hok_iff.2 h)
        simp only [cst']
        rw [nextState_not_ok_local _ _ _ _ _ _ hok,
          nextState_not_ok_local _ _ _ _ _ _ hnok']
        exact ⟨hn, by simp only [projState, schedHandle_proj_member hs _ hv]⟩
    | none =>
      have e1 : projTr d dA cst (.local_ dest ctx l) = .global .noop := by
        simp [projTr, hf, ZeroExtensionSpec.projBase, hv]
      rw [e1, JoinNetworkImplementation.nextState_noop]
      by_cases hok : EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l)
      · obtain ⟨x, hx⟩ : ∃ x, cst.nodes[dest]? = some (some x) := by
          have := hok.2.1
          rw [getElem!_eq] at this
          rcases h' : cst.nodes[dest]? with _ | _ | x <;> simp_all
        have hx' := hn.2 _ _ hx
        rcases x with _ | ⟨dd, n⟩
        swap
        · simp only at hx'; rw [hv] at hx'; simp at hx'
        have hnb : cst.nodes[dest]! = some none := by rw [getElem!_eq, hx]; rfl
        simp only [cst']
        rw [JoinNetwork2Implementation.nextState_local_ok _ _ _ _ _ _ _ hok _ hnb]
        simp only [ZeroExtensionProgram.handle,
          JoinNetwork2Implementation.localInput,
          schedTransmit_empty]
        have hset : cst.nodes.set dest (some none) = cst.nodes := by
          have hdl : dest < cst.nodes.length := hok.1
          have : cst.nodes[dest] = some none := by
            rw [List.getElem?_eq_getElem hdl] at hx
            exact Option.some.inj hx
          rw [← this]
          exact List.set_getElem_self hdl
        rw [hset]
        exact ⟨hn, by simp only [projState, schedHandle_proj_other hs _ hv]⟩
      · simp only [cst']
        rw [nextState_not_ok_local _ _ _ _ _ _ hok]
        exact ⟨hn, by simp only [projState, schedHandle_proj_other hs _ hv]⟩

end

end ZeroExtensionNetwork
