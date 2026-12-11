import Framework.Netaux.RankView
import Framework.Std.Program.ZeroExtensionProgram

open Runtime (PublicKey NodeID Address)
open EnumeratedNetwork (Cryptosystem Envelope)

namespace ZeroExtensionRanks

structure Sub (dA d : Runtime.Members) : Prop where
  keys : dA.keys ⊆ d.keys

def AddrSub (dA d : Runtime.Directory) : Prop :=
  ∀ k ∈ dA.keys, dA.address? k = d.address? k

theorem restrict_sub (d : Runtime.Directory) (p : PublicKey → Bool) :
    Sub (ZeroExtensionProgram.restrict d p) d :=
  ⟨Finset.filter_subset _ _⟩

theorem restrict_addrSub (d : Runtime.Directory) (p : PublicKey → Bool) :
    AddrSub (ZeroExtensionProgram.restrict d p) d := by
  intro k hk
  have hk' : k ∈ d.keys := (Finset.mem_filter.1 hk).1
  rw [Runtime.Directory.address?_of_mem hk,
      Runtime.Directory.address?_of_mem hk']
  rfl

section
variable (d dA : Runtime.Members)

def toMember (j : Nat) : Option Nat := (d.key? j).bind dA.rank?

def toFull (i : Nat) : Nat := RankView.rank d (RankView.keyAt dA i)

def srcOf (j : Nat) : Nat := (toMember d dA j).getD (dA.size + j)

def srcBack (k : Nat) : Nat :=
    if k < dA.size then toFull d dA k else k - dA.size

end

def memberCryptoAt {NN : Type} (d : Runtime.Members) (crypto : Cryptosystem NN)
    (dA : Runtime.Directory) : Cryptosystem NN :=
  { members := dA.toMembers,
    sig := fun p => crypto.sig (srcBack d dA p.1, p.2.1, p.2.2),
    hash := crypto.hash, unhash := crypto.unhash,
    unhash_hash := crypto.unhash_hash }

def memberCrypto {NN : Type} (crypto : Cryptosystem NN)
  (dA : Runtime.Directory) :
    Cryptosystem NN :=
  { members := dA.toMembers,
    sig := fun p => crypto.sig (srcBack crypto.members dA p.1, p.2.1, p.2.2),
    hash := crypto.hash, unhash := crypto.unhash,
    unhash_hash := crypto.unhash_hash }

@[simp] theorem memberCryptoAt_hash {NN : Type} (d : Runtime.Members)
    (crypto : Cryptosystem NN) (dA : Runtime.Directory) :
    (memberCryptoAt d crypto dA).hash = crypto.hash := rfl

@[simp] theorem memberCrypto_hash {NN : Type} (crypto : Cryptosystem NN)
    (dA : Runtime.Directory) : (memberCrypto crypto dA).hash = crypto.hash :=
  rfl

@[simp] theorem memberCryptoAt_directory {NN : Type} (crypto : Cryptosystem NN)
    (dA : Runtime.Directory) :
    memberCryptoAt crypto.members crypto dA = memberCrypto crypto dA := rfl

def memberCryptoAddr {NN : Type} (crypto : Cryptosystem NN)
    (dA : Runtime.Directory) :
    EnumeratedNetwork.Addresses (memberCrypto crypto dA).members :=
  dA.addr

@[simp] theorem memberCrypto_directory_memberCryptoAddr {NN : Type}
    (crypto : Cryptosystem NN) (dA : Runtime.Directory) :
    (memberCrypto crypto dA).directory (memberCryptoAddr crypto dA) =
      dA :=
  rfl

@[simp] theorem memberCrypto_members {NN : Type}
    (crypto : Cryptosystem NN) (dA : Runtime.Directory) :
    (memberCrypto crypto dA).members = dA.toMembers :=
  rfl

def memberAddresses {NN : Type} (d : Runtime.Members) (crypto : Cryptosystem NN)
    (dA : Runtime.Directory) :
    EnumeratedNetwork.Addresses (memberCryptoAt d crypto dA).members :=
  dA.addr

@[simp] theorem memberCryptoAt_directory_memberAddresses {NN : Type}
    (d : Runtime.Members) (crypto : Cryptosystem NN) (dA : Runtime.Directory) :
    (memberCryptoAt d crypto dA).directory (memberAddresses d crypto dA) = dA :=
  rfl

section
variable {d dA : Runtime.Members}

theorem rank?_lt {dir : Runtime.Members} {k : PublicKey} {i : Nat}
    (h : dir.rank? k = some i) : i < dir.size := by
  have := Runtime.Members.key?_rank? h
  unfold Runtime.Members.key? at this
  simpa using (List.getElem?_eq_some_iff.mp this).1

theorem toMember_some {j i : Nat} (h : toMember d dA j = some i) :
    i < dA.size ∧ j < d.size ∧ toFull d dA i = j := by
  unfold toMember at h
  match hk : d.key? j with
  | none => simp [hk] at h
  | some k =>
    simp only [hk, Option.bind_some] at h
    have hj : j < d.size := rank?_lt (Runtime.Members.rank?_key? hk)
    refine ⟨rank?_lt h, hj, ?_⟩
    have hka : RankView.keyAt dA i = k := by
      simp [RankView.keyAt, Runtime.Members.key?_rank? h]
    simp only [toFull, hka]
    exact RankView.rank_of_rank? (Runtime.Members.rank?_key? hk)

theorem keyAt_toFull (hs : Sub dA d) {i : Nat} (hi : i < dA.size) :
    RankView.keyAt d (toFull d dA i) = RankView.keyAt dA i := by
  have hm := RankView.keyAt_mem hi
  exact RankView.keyAt_rank (hs.1 hm)

theorem toFull_lt (hs : Sub dA d) {i : Nat} (hi : i < dA.size) :
    toFull d dA i < d.size :=
  RankView.rank_lt (hs.1 (RankView.keyAt_mem hi))

theorem toMember_toFull (hs : Sub dA d) {i : Nat} (hi : i < dA.size) :
    toMember d dA (toFull d dA i) = some i := by
  unfold toMember
  rw [RankView.key?_of_lt (toFull_lt hs hi), keyAt_toFull hs hi]
  simp only [Option.bind_some]
  exact Runtime.Members.rank?_key? (RankView.key?_of_lt hi)

theorem toFull_inj (hs : Sub dA d) {i i' : Nat} (hi : i < dA.size)
    (hi' : i' < dA.size) (h : toFull d dA i = toFull d dA i') : i = i' := by
  have := toMember_toFull hs hi
  rw [h, toMember_toFull hs hi'] at this
  exact (Option.some_injective _ this).symm

theorem srcBack_srcOf (j : Nat) : srcBack d dA (srcOf d dA j) = j := by
  unfold srcOf
  match h : toMember d dA j with
  | some i =>
    obtain ⟨hi, -, he⟩ := toMember_some h
    simp [srcBack, hi, he]
  | none => simp [srcBack]

theorem srcOf_inj {j j' : Nat} (h : srcOf d dA j = srcOf d dA j') : j = j' := by
  rw [← srcBack_srcOf (d := d) (dA := dA) j, h, srcBack_srcOf]

theorem srcOf_toFull (hs : Sub dA d) {i : Nat} (hi : i < dA.size) :
    srcOf d dA (toFull d dA i) = i := by
  simp [srcOf, toMember_toFull hs hi]

theorem srcOf_of_toMember {j i : Nat} (h : toMember d dA j = some i) :
    srcOf d dA j = i := by
  simp [srcOf, h]

theorem srcBack_lt {i : Nat} (hi : i < dA.size) :
    srcBack d dA i = toFull d dA i := by
  simp [srcBack, hi]

theorem address?_of_keyOfAddress? {dir : Runtime.Directory} {a : Address}
    {k : PublicKey} (h : dir.keyOfAddress? a = some k) :
    dir.address? k = some a := by
  unfold Runtime.Directory.keyOfAddress? at h
  simpa using List.find?_some h

theorem resolve_member {d dA : Runtime.Directory} (hs : AddrSub dA d)
    (a : Address) :
    (dA.keyOfAddress? a).bind dA.rank? =
      ((d.keyOfAddress? a).bind d.rank?).bind (toMember d dA) := by
  match hk : d.keyOfAddress? a with
  | some k =>
    have hkd : k ∈ d.keys := RankView.mem_of_keyOfAddress? hk
    have had := address?_of_keyOfAddress? hk
    have hr := RankView.rank?_of_mem hkd
    simp only [Option.bind_some, hr, toMember, Runtime.Members.key?_rank? hr]
    by_cases hka : k ∈ dA.keys
    · have : dA.address? k = some a := by rw [hs k hka]; exact had
      rw [Runtime.Directory.keyOfAddress?_address? this]
      rfl
    · rw [RankView.rank?_eq_none hka]
      match hk' : dA.keyOfAddress? a with
      | none => rfl
      | some k' =>
        have hk'm := RankView.mem_of_keyOfAddress? hk'
        have h' := address?_of_keyOfAddress? hk'
        rw [hs k' hk'm] at h'
        have := Runtime.Directory.address?_inj h' had
        exact absurd (this ▸ hk'm) hka
  | none =>
    simp only [Option.bind_none]
    match hk' : dA.keyOfAddress? a with
    | none => rfl
    | some k' =>
      have hk'm := RankView.mem_of_keyOfAddress? hk'
      have h' := address?_of_keyOfAddress? hk'
      rw [hs k' hk'm] at h'
      rw [Runtime.Directory.keyOfAddress?_address? h'] at hk
      cases hk

end

open Classical in
theorem verifyKey_memberCrypto {NN : Type} (crypto crypto' : Cryptosystem NN)
    (F : Finset PublicKey) (h h' : List Bool) (s s' : Finset Envelope)
    (hF : F ⊆ crypto'.members.keys)
    (hin : ∀ k ∈ F, ∀ i j, crypto'.members.rank? k = some i →
      crypto.members.rank? k = some j →
      (∀ m n, crypto'.sig (i, m, n) = crypto.sig (j, m, n)) ∧
      ((i < h'.length ∧ h'[i]! = true) ↔ (j < h.length ∧ h[j]! = true)) ∧
      (∀ m, Envelope.mk i m ∈ s' ↔ Envelope.mk j m ∈ s))
    (hout : ∀ k i, crypto'.members.rank? k = some i →
      ¬ (k ∈ F ∧ k ∈ crypto.members.keys) →
      (i < h'.length ∧ h'[i]! = true) ∧ ∀ m, Envelope.mk i m ∉ s') :
    EnumeratedNetwork.verifyKey crypto' h' s' =
      ZeroExtensionProgram.filterVerify F
        (EnumeratedNetwork.verifyKey crypto h s) := by
  funext k m sig
  ext u
  unfold ZeroExtensionProgram.filterVerify
  by_cases hk : k ∈ F
  · have hk' : k ∈ crypto'.members.keys := hF hk
    have hi := RankView.rank?_of_mem hk'
    simp only [hk, ite_true, EnumeratedNetwork.verifyKey, hi]
    by_cases hkd : k ∈ crypto.members.keys
    · have hj := RankView.rank?_of_mem hkd
      simp only [hj]
      obtain ⟨hsig, hhon, hsg⟩ := hin k hk _ _ hi hj
      simp only [EnumeratedNetwork.verify, EnumeratedNetwork.ValidSig, hsig,
        hhon, hsg]
      exact decide_eq_decide.mpr Iff.rfl
    · simp only [RankView.rank?_eq_none hkd]
      obtain ⟨hhon, hsg⟩ := hout k _ hi (fun hh => hkd hh.2)
      simp only [EnumeratedNetwork.verify]
      exact decide_eq_false (fun ⟨_, hh⟩ => hsg m (hh hhon))
  · simp only [hk, ite_false]
    match hr : crypto'.members.rank? k with
    | none => simp [EnumeratedNetwork.verifyKey, hr]
    | some i =>
      obtain ⟨hhon, hsg⟩ := hout k _ hr (fun hh => hk hh.1)
      simp only [EnumeratedNetwork.verifyKey, hr, EnumeratedNetwork.verify]
      exact decide_eq_false (fun ⟨_, hh⟩ => hsg m (hh hhon))

def wCrypto {NN : Type} (crypto : Cryptosystem NN) (D : Runtime.Members) :
    Cryptosystem NN :=
  { members := D,
    sig := fun p => crypto.sig (RankView.rank crypto.members
      (RankView.keyAt D p.1), p.2.1, p.2.2),
    hash := crypto.hash, unhash := crypto.unhash,
    unhash_hash := crypto.unhash_hash }

@[simp] theorem wCrypto_hash {NN : Type} (crypto : Cryptosystem NN)
    (D : Runtime.Members) : (wCrypto crypto D).hash = crypto.hash := rfl

def wHonest (d D : Runtime.Members) (F : Finset PublicKey) (h : List Bool) :
    List Bool :=
  List.ofFn (n := D.size) fun i =>
    if RankView.keyAt D i ∈ F ∧ RankView.keyAt D i ∈ d.keys then
      decide (RankView.rank d (RankView.keyAt D i) < h.length) &&
        h[RankView.rank d (RankView.keyAt D i)]!
    else true

def wSigned (d D : Runtime.Members) (F : Finset PublicKey)
    (s : Finset Envelope) : Finset Envelope :=
  (s.filter fun e => e.src < d.size ∧ RankView.keyAt d e.src ∈ F ∧
      RankView.keyAt d e.src ∈ D.keys).image
    fun e => ⟨RankView.rank D (RankView.keyAt d e.src), e.msg⟩

theorem verifyKey_w {NN : Type} (crypto : Cryptosystem NN)
    (D : Runtime.Members) (F : Finset PublicKey) (hF : F ⊆ D.keys)
    (h : List Bool) (s : Finset Envelope) :
    EnumeratedNetwork.verifyKey (wCrypto crypto D)
        (wHonest crypto.members D F h) (wSigned crypto.members D F s) =
      ZeroExtensionProgram.filterVerify F
        (EnumeratedNetwork.verifyKey crypto h s) := by
  have hlen : (wHonest crypto.members D F h).length = D.size := by
    simp [wHonest]
  have hget : ∀ i (hi : i < D.size), (wHonest crypto.members D F h)[i]! =
      if RankView.keyAt D i ∈ F ∧
        RankView.keyAt D i ∈ crypto.members.keys then
        decide
          (RankView.rank crypto.members (RankView.keyAt D i) < h.length) &&
          h[RankView.rank crypto.members (RankView.keyAt D i)]!
      else true := by
    intro i hi
    rw [getElem!_pos _ _ (by rw [hlen]; exact hi)]
    simp [wHonest]
  apply verifyKey_memberCrypto crypto (wCrypto crypto D) F _ _ _ _ hF
  · intro k hk i j hi hj
    simp only [wCrypto] at hi
    have hil : i < D.size := rank?_lt hi
    have hka : RankView.keyAt D i = k := by
      simp [RankView.keyAt, Runtime.Members.key?_rank? hi]
    have hkd : k ∈ crypto.members.keys := RankView.mem_of_rank? hj
    have hrj : RankView.rank crypto.members k = j := RankView.rank_of_rank? hj
    refine ⟨fun m n => by simp [wCrypto, hka, hrj], ?_, fun m => ?_⟩
    · rw [hlen, hget i hil, hka, ite_eq_left ⟨hk, hkd⟩, hrj]
      simp [hil]
    · simp only [wSigned, Finset.mem_image, Finset.mem_filter,
          Envelope.mk.injEq]
      constructor
      · rintro ⟨e, ⟨he, hsl, -, hD⟩, hsrc, rfl⟩
        have hik : RankView.rank D k = i := RankView.rank_of_rank? hi
        have := RankView.rank_inj hD (hF hk) (hsrc.trans hik.symm)
        have hes : e.src = j := by rw [← hrj, ← this, RankView.rank_keyAt hsl]
        rw [← hes]
        exact he
      · intro he
        have hjl : j < crypto.members.size := rank?_lt hj
        have hkj : RankView.keyAt crypto.members j = k := by
          simp [RankView.keyAt, Runtime.Members.key?_rank? hj]
        refine ⟨⟨j, m⟩, ⟨he, hjl, by rw [hkj]; exact hk,
          by rw [hkj]; exact hF hk⟩, ?_, rfl⟩
        simp only [hkj]
        exact RankView.rank_of_rank? hi
  · intro k i hi hk
    simp only [wCrypto] at hi
    have hil : i < D.size := rank?_lt hi
    have hka : RankView.keyAt D i = k := by
      simp [RankView.keyAt, Runtime.Members.key?_rank? hi]
    refine ⟨⟨by rw [hlen]; exact hil, ?_⟩, fun m hm => ?_⟩
    · rw [hget i hil, hka, ite_eq_right hk]
    · simp only [wSigned, Finset.mem_image, Finset.mem_filter,
        Envelope.mk.injEq] at hm
      obtain ⟨e, ⟨-, hsl, hF', hD⟩, hsrc, -⟩ := hm
      have hkm : k ∈ D.keys := RankView.mem_of_rank? hi
      have := RankView.rank_inj hD hkm
          (by rw [hsrc, ← hka, RankView.rank_keyAt hil])
      rw [this] at hF'
      exact hk ⟨hF', by rw [← this]; exact RankView.keyAt_mem hsl⟩

end ZeroExtensionRanks
