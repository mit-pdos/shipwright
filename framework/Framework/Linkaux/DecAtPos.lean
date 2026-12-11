import Framework.Linkaux.DecAt
import Framework.Linkaux.Spec2
import Framework.Std.Program.ProgramBuilder

namespace DecAt

@[inline] def tag {M : Type} (t : UInt8) (g : Dec M) : Dec M :=
  fun data i =>
    if h : i < data.size then
      if data[i] == t then g data (i + 1) else none
    else none

def Proj1 {M1 M2 : Type} (g : Dec (JoinProgram2Sum.U2 M1 M2)) (g1 : Dec M1) : Prop :=
  ∀ data i, SumCodec2.decode1 (fun _ => g data i) data = g1 data i

def Proj2 {M1 M2 : Type} (g : Dec (JoinProgram2Sum.U2 M1 M2)) (g2 : Dec M2) : Prop :=
  ∀ data i, SumCodec2.decode2 (fun _ => g data i) data = g2 data i

theorem proj1_fold2 {M1 M2 : Type} (d1 : Dec M1) (d2 : Dec M2) :
    Proj1 (fold2 d1 d2) (tag 0 d1) := by
  intro data i
  simp only [SumCodec2.decode1, fold2, tag]
  by_cases hi : i < data.size
  · simp only [hi, ↓reduceDIte]
    by_cases h0 : data[i] == 0
    · simp only [h0, ↓reduceIte]; cases d1 data (i + 1) <;> rfl
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : data[i] == 1
      · simp only [h1, ↓reduceIte]; cases d2 data (i + 1) <;> rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
  · simp only [hi, ↓reduceDIte]

theorem proj2_fold2 {M1 M2 : Type} (d1 : Dec M1) (d2 : Dec M2) :
    Proj2 (fold2 d1 d2) (tag 1 d2) := by
  intro data i
  simp only [SumCodec2.decode2, fold2, tag]
  by_cases hi : i < data.size
  · simp only [hi, ↓reduceDIte]
    by_cases h0 : data[i] == 0
    · have h1 : (data[i] == 1) = false := by
        simp only [beq_iff_eq] at h0; simp [h0]
      simp only [h0, h1, ↓reduceIte]; cases d1 data (i + 1) <;> rfl
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : data[i] == 1
      · simp only [h1, ↓reduceIte]; cases d2 data (i + 1) <;> rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
  · simp only [hi, ↓reduceDIte]

theorem proj1_tag {M1 M2 : Type} (t : UInt8) {g : Dec (JoinProgram2Sum.U2 M1 M2)}
    {g1 : Dec M1} (h : Proj1 g g1) : Proj1 (tag t g) (tag t g1) := by
  intro data i
  simp only [tag]
  by_cases hi : i < data.size
  · simp only [hi, ↓reduceDIte]
    by_cases ht : data[i] == t
    · simp only [ht, ↓reduceIte]; exact h data (i + 1)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [hi, ↓reduceDIte]; rfl

theorem proj2_tag {M1 M2 : Type} (t : UInt8) {g : Dec (JoinProgram2Sum.U2 M1 M2)}
    {g2 : Dec M2} (h : Proj2 g g2) : Proj2 (tag t g) (tag t g2) := by
  intro data i
  simp only [tag]
  by_cases hi : i < data.size
  · simp only [hi, ↓reduceDIte]
    by_cases ht : data[i] == t
    · simp only [ht, ↓reduceIte]; exact h data (i + 1)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [hi, ↓reduceDIte]; rfl

theorem spec_codec1 {M1 M2 : Type} {c : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)}
    {g : Dec (JoinProgram2Sum.U2 M1 M2)} {g1 : Dec M1} (hs : Spec c g) (hp : Proj1 g g1) :
    Spec (SumCodec2.codec1 c) g1 := by
  intro data i
  rw [← hp data i]
  simp only [SumCodec2.codec1, SumCodec2.decode1, hs data i]

theorem spec_codec2 {M1 M2 : Type} {c : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)}
    {g : Dec (JoinProgram2Sum.U2 M1 M2)} {g2 : Dec M2} (hs : Spec c g) (hp : Proj2 g g2) :
    Spec (SumCodec2.codec2 c) g2 := by
  intro data i
  rw [← hp data i]
  simp only [SumCodec2.codec2, SumCodec2.decode2, hs data i]

@[inline] def posCodec {M : Type} (e : Codec.Encoder M Codec.BytesT) (g : Dec M) :
    Codec.Bytes M :=
  ⟨e, fun data => g data 0⟩

theorem posCodec_eq {M : Type} {c : Codec.Bytes M} {g : Dec M} {e : Codec.Encoder M Codec.BytesT}
    (hs : Spec c g) (he : c.enc = e) : c = posCodec e g := by
  cases c with
  | mk enc dec =>
    subst he
    simp only [posCodec, Codec.Codec.mk.injEq, true_and]
    funext data
    rw [hs]; simp

@[inline] def projP1 {M1 M2 : Type} (p : Codec.Bytes M1)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (evt : Runtime.Event) :
    Codec.Bytes M1 :=
  match evt with
  | .message msg _ =>
    match codec.dec msg with
    | some (.first v) => ProgramBuilder.specOf p msg (some v)
    | _ => p
  | _ => p

@[inline] def projP2 {M1 M2 : Type} (p : Codec.Bytes M2)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (evt : Runtime.Event) :
    Codec.Bytes M2 :=
  match evt with
  | .message msg _ =>
    match codec.dec msg with
    | some (.second v) => ProgramBuilder.specOf p msg (some v)
    | _ => p
  | _ => p

theorem projP1_eq {M1 M2 : Type} {p : Codec.Bytes M1}
    {codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)} (evt : Runtime.Event)
    (h : SumCodec2.codec1 codec = p) : SumCodec2.codec1 codec = projP1 p codec evt := by
  subst h
  cases evt with
  | message msg sigs =>
    simp only [projP1]
    cases hd : codec.dec msg with
    | none => rfl
    | some u =>
      cases u with
      | first v =>
        exact (ProgramBuilder.specOf_eq _ _ _ (by
          simp only [SumCodec2.codec1, SumCodec2.decode1, hd])).symm
      | second v => rfl
  | interrupt => rfl
  | timeout t => rfl

theorem projP2_eq {M1 M2 : Type} {p : Codec.Bytes M2}
    {codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)} (evt : Runtime.Event)
    (h : SumCodec2.codec2 codec = p) : SumCodec2.codec2 codec = projP2 p codec evt := by
  subst h
  cases evt with
  | message msg sigs =>
    simp only [projP2]
    cases hd : codec.dec msg with
    | none => rfl
    | some u =>
      cases u with
      | second v =>
        exact (ProgramBuilder.specOf_eq _ _ _ (by
          simp only [SumCodec2.codec2, SumCodec2.decode2, hd])).symm
      | first v => rfl
  | interrupt => rfl
  | timeout t => rfl

@[inline] def natK {M : Type} (s : Nat) (g : Dec M) : Dec M :=
  fun data i =>
    let r := StreamCodec.decodeNatAt data i
    if r.1 == s then g data r.2 else none

def ProjK {M : Type} (g : Dec (Nat × M)) (s : Nat) (gk : Dec M) : Prop :=
  ∀ data i, JoinProgram.decoderAt (fun _ => g data i) s data = gk data i

theorem projK_nat {M : Type} (d : Dec M) (s : Nat) : ProjK (nat d) s (natK s d) := by
  intro data i
  simp only [JoinProgram.decoderAt, nat, natK]
  cases d data (StreamCodec.decodeNatAt data i).2 with
  | none => simp
  | some v =>
    by_cases h : (StreamCodec.decodeNatAt data i).1 = s
    · simp [h]
    · simp [h]

theorem projK_tag {M : Type} (t : UInt8) {g : Dec (Nat × M)} {s : Nat} {gk : Dec M}
    (h : ProjK g s gk) : ProjK (tag t g) s (tag t gk) := by
  intro data i
  simp only [tag]
  by_cases hi : i < data.size
  · simp only [hi, ↓reduceDIte]
    by_cases ht : data[i] == t
    · simp only [ht, ↓reduceIte]; exact h data (i + 1)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [hi, ↓reduceDIte]; rfl

theorem projK_natK {M : Type} (k : Nat) {g : Dec (Nat × M)} {s : Nat} {gk : Dec M}
    (h : ProjK g s gk) : ProjK (natK k g) s (natK k gk) := by
  intro data i
  simp only [natK]
  by_cases hk : (StreamCodec.decodeNatAt data i).1 == k
  · simp only [hk, ↓reduceIte]; exact h data _
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]; rfl

theorem proj1_natK {M1 M2 : Type} (k : Nat) {g : Dec (JoinProgram2Sum.U2 M1 M2)}
    {g1 : Dec M1} (h : Proj1 g g1) : Proj1 (natK k g) (natK k g1) := by
  intro data i
  simp only [natK]
  by_cases hk : (StreamCodec.decodeNatAt data i).1 == k
  · simp only [hk, ↓reduceIte]; exact h data _
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]; rfl

theorem proj2_natK {M1 M2 : Type} (k : Nat) {g : Dec (JoinProgram2Sum.U2 M1 M2)}
    {g2 : Dec M2} (h : Proj2 g g2) : Proj2 (natK k g) (natK k g2) := by
  intro data i
  simp only [natK]
  by_cases hk : (StreamCodec.decodeNatAt data i).1 == k
  · simp only [hk, ↓reduceIte]; exact h data _
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]; rfl

theorem spec_codecAt {M : Type} {c : Codec.Bytes (Nat × M)} {g : Dec (Nat × M)}
    {s : Nat} {gk : Dec M} (hs : Spec c g) (hp : ProjK g s gk) :
    Spec (JoinProgram.codecAt c s) gk := by
  intro data i
  rw [← hp data i]
  simp only [JoinProgram.codecAt, JoinProgram.decoderAt, hs data i]

theorem espec_codec1 {M1 M2 : Type} {c : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)}
    {e : Enc (JoinProgram2Sum.U2 M1 M2)} (h : ESpec c e) :
    ESpec (SumCodec2.codec1 c) (fun buf m => e buf (.first m)) :=
  fun buf m => h buf (.first m)

theorem espec_codec2 {M1 M2 : Type} {c : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)}
    {e : Enc (JoinProgram2Sum.U2 M1 M2)} (h : ESpec c e) :
    ESpec (SumCodec2.codec2 c) (fun buf m => e buf (.second m)) :=
  fun buf m => h buf (.second m)

theorem espec_codecAt {M : Type} {c : Codec.Bytes (Nat × M)} {e : Enc (Nat × M)}
    (h : ESpec c e) (s : Nat) :
    ESpec (JoinProgram.codecAt c s) (fun buf m => e buf (s, m)) :=
  fun buf m => h buf (s, m)

@[inline] def specK {M : Type} (g : Dec M) (e : Enc M) (msg : Runtime.Message)
    (r : Option M) : Codec.Bytes M :=
  { enc := fun m => e (ByteArray.emptyWithCapacity 64) m,
    dec := fun data => if ProgramBuilder.sameBytes data msg then r else g data 0 }

theorem specK_eq {M : Type} {c : Codec.Bytes M} {g : Dec M} {e : Enc M}
    (hs : Spec c g) (he : ESpec c e) (msg : Runtime.Message) (r : Option M) :
    specK g e msg r = ProgramBuilder.specOf c msg r := by
  conv_rhs => rw [← codecOfE_eq hs he]
  rfl

def Proj31 {M1 M2 M3 : Type} (g : Dec (JoinProgram3.U3 M1 M2 M3)) (g1 : Dec M1) : Prop :=
  ∀ data i, AbstractProtocol3.decode1 (fun _ => g data i) data = g1 data i
def Proj32 {M1 M2 M3 : Type} (g : Dec (JoinProgram3.U3 M1 M2 M3)) (g2 : Dec M2) : Prop :=
  ∀ data i, AbstractProtocol3.decode2 (fun _ => g data i) data = g2 data i
def Proj33 {M1 M2 M3 : Type} (g : Dec (JoinProgram3.U3 M1 M2 M3)) (g3 : Dec M3) : Prop :=
  ∀ data i, AbstractProtocol3.decode3 (fun _ => g data i) data = g3 data i

theorem proj31_fold3 {M1 M2 M3 : Type} (d1 : Dec M1) (d2 : Dec M2) (d3 : Dec M3) :
    Proj31 (fold3 d1 d2 d3) (tag 0 d1) := by
  intro data i
  simp only [AbstractProtocol3.decode1, fold3, tag]
  cases d1 data (i+1) <;> cases d2 data (i+1) <;> cases d3 data (i+1) <;> split_ifs <;> simp_all

theorem proj32_fold3 {M1 M2 M3 : Type} (d1 : Dec M1) (d2 : Dec M2) (d3 : Dec M3) :
    Proj32 (fold3 d1 d2 d3) (tag 1 d2) := by
  intro data i
  simp only [AbstractProtocol3.decode2, fold3, tag]
  cases d1 data (i+1) <;> cases d2 data (i+1) <;> cases d3 data (i+1) <;> split_ifs <;> simp_all

theorem proj33_fold3 {M1 M2 M3 : Type} (d1 : Dec M1) (d2 : Dec M2) (d3 : Dec M3) :
    Proj33 (fold3 d1 d2 d3) (tag 2 d3) := by
  intro data i
  simp only [AbstractProtocol3.decode3, fold3, tag]
  cases d1 data (i+1) <;> cases d2 data (i+1) <;> cases d3 data (i+1) <;> split_ifs <;> simp_all

theorem proj31_tag {M1 M2 M3 : Type} (t : UInt8) {g : Dec (JoinProgram3.U3 M1 M2 M3)}
    {g1 : Dec M1} (h : Proj31 g g1) : Proj31 (tag t g) (tag t g1) := by
  intro data i
  simp only [tag]
  by_cases hi : i < data.size
  · simp only [hi, ↓reduceDIte]
    by_cases ht : data[i] == t
    · simp only [ht, ↓reduceIte]; exact h data (i + 1)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [hi, ↓reduceDIte]; rfl

theorem proj32_tag {M1 M2 M3 : Type} (t : UInt8) {g : Dec (JoinProgram3.U3 M1 M2 M3)}
    {g2 : Dec M2} (h : Proj32 g g2) : Proj32 (tag t g) (tag t g2) := by
  intro data i
  simp only [tag]
  by_cases hi : i < data.size
  · simp only [hi, ↓reduceDIte]
    by_cases ht : data[i] == t
    · simp only [ht, ↓reduceIte]; exact h data (i + 1)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [hi, ↓reduceDIte]; rfl

theorem proj33_tag {M1 M2 M3 : Type} (t : UInt8) {g : Dec (JoinProgram3.U3 M1 M2 M3)}
    {g3 : Dec M3} (h : Proj33 g g3) : Proj33 (tag t g) (tag t g3) := by
  intro data i
  simp only [tag]
  by_cases hi : i < data.size
  · simp only [hi, ↓reduceDIte]
    by_cases ht : data[i] == t
    · simp only [ht, ↓reduceIte]; exact h data (i + 1)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [hi, ↓reduceDIte]; rfl

theorem proj31_natK {M1 M2 M3 : Type} (k : Nat) {g : Dec (JoinProgram3.U3 M1 M2 M3)}
    {g1 : Dec M1} (h : Proj31 g g1) : Proj31 (natK k g) (natK k g1) := by
  intro data i
  simp only [natK]
  by_cases hk : (StreamCodec.decodeNatAt data i).1 == k
  · simp only [hk, ↓reduceIte]; exact h data _
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]; rfl

theorem proj32_natK {M1 M2 M3 : Type} (k : Nat) {g : Dec (JoinProgram3.U3 M1 M2 M3)}
    {g2 : Dec M2} (h : Proj32 g g2) : Proj32 (natK k g) (natK k g2) := by
  intro data i
  simp only [natK]
  by_cases hk : (StreamCodec.decodeNatAt data i).1 == k
  · simp only [hk, ↓reduceIte]; exact h data _
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]; rfl

theorem proj33_natK {M1 M2 M3 : Type} (k : Nat) {g : Dec (JoinProgram3.U3 M1 M2 M3)}
    {g3 : Dec M3} (h : Proj33 g g3) : Proj33 (natK k g) (natK k g3) := by
  intro data i
  simp only [natK]
  by_cases hk : (StreamCodec.decodeNatAt data i).1 == k
  · simp only [hk, ↓reduceIte]; exact h data _
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]; rfl

theorem spec_codec31 {M1 M2 M3 : Type} {c : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)}
    {g : Dec (JoinProgram3.U3 M1 M2 M3)} {g1 : Dec M1} (hs : Spec c g) (hp : Proj31 g g1) :
    Spec (SumCodec3.codec1 c) g1 := by
  intro data i
  rw [← hp data i]
  simp only [SumCodec3.codec1, AbstractProtocol3.decode1, hs data i]

theorem spec_codec32 {M1 M2 M3 : Type} {c : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)}
    {g : Dec (JoinProgram3.U3 M1 M2 M3)} {g2 : Dec M2} (hs : Spec c g) (hp : Proj32 g g2) :
    Spec (SumCodec3.codec2 c) g2 := by
  intro data i
  rw [← hp data i]
  simp only [SumCodec3.codec2, AbstractProtocol3.decode2, hs data i]

theorem spec_codec33 {M1 M2 M3 : Type} {c : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)}
    {g : Dec (JoinProgram3.U3 M1 M2 M3)} {g3 : Dec M3} (hs : Spec c g) (hp : Proj33 g g3) :
    Spec (SumCodec3.codec3 c) g3 := by
  intro data i
  rw [← hp data i]
  simp only [SumCodec3.codec3, AbstractProtocol3.decode3, hs data i]

theorem espec_codec31 {M1 M2 M3 : Type} {c : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)}
    {e : Enc (JoinProgram3.U3 M1 M2 M3)} (h : ESpec c e) :
    ESpec (SumCodec3.codec1 c) (fun buf m => e buf (.preprepare m)) :=
  fun buf m => h buf (.preprepare m)

theorem espec_codec32 {M1 M2 M3 : Type} {c : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)}
    {e : Enc (JoinProgram3.U3 M1 M2 M3)} (h : ESpec c e) :
    ESpec (SumCodec3.codec2 c) (fun buf m => e buf (.prepare m)) :=
  fun buf m => h buf (.prepare m)

theorem espec_codec33 {M1 M2 M3 : Type} {c : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)}
    {e : Enc (JoinProgram3.U3 M1 M2 M3)} (h : ESpec c e) :
    ESpec (SumCodec3.codec3 c) (fun buf m => e buf (.commit m)) :=
  fun buf m => h buf (.commit m)

end DecAt
