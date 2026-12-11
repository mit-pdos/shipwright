import Framework.Pbftaux.Spec.SpecLibrary
import Lib4.CoreReq.Transmissions

open Runtime (NodeID Time Event Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

theorem remove_eq (xs : List Key) (key : Key) :
    CoreImplementation.remove xs key =
      CoreAPI.remove xs key := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    rw [CoreImplementation.remove, CoreAPI.remove]
    by_cases h : xs.length = 0
    · simp [h]
    · simp only [h, ↓reduceDIte]
      rw [ih (xs.drop 1).length (by simp; omega) (xs.drop 1) rfl]

def SameClient (n : CoreReqImplementation.Node)
    (n' : CoreReqImplementation.Node) : Prop :=
  n'.params = n.params ∧
  n'.time = n.time ∧
  n'.sent = n.sent

def HeldSub (n : CoreReqImplementation.Node)
    (n' : CoreReqImplementation.Node) : Prop :=
  ∀ key, key ∈ n'.held → key ∈ n.held ∧ n'.held.get! key = n.held.get! key

theorem mc_same_held_refl (n : CoreReqImplementation.Node) :
    SameClient n n ∧ HeldSub n n :=
  ⟨⟨rfl, rfl, rfl⟩, fun _ hk => ⟨hk, rfl⟩⟩

theorem mc_same_held_trans (n1 n2 n3 : CoreReqImplementation.Node)
    (h1 : SameClient n1 n2 ∧ HeldSub n1 n2)
    (h2 : SameClient n2 n3 ∧ HeldSub n2 n3) :
    SameClient n1 n3 ∧ HeldSub n1 n3 := by
  obtain ⟨⟨a1, a5, a6⟩, ha⟩ := h1
  obtain ⟨⟨b1, b5, b6⟩, hb⟩ := h2
  refine ⟨⟨b1.trans a1, b5.trans a5, b6.trans a6⟩, ?_⟩
  intro k hk
  obtain ⟨hk1, hk2⟩ := hb k hk
  obtain ⟨hk3, hk4⟩ := ha k hk1
  exact ⟨hk3, hk2.trans hk4⟩

theorem mc_same_heldOf (n n' : CoreReqImplementation.Node)
    (h1 : n'.params = n.params) (h5 : n'.time = n.time)
    (h6 : n'.sent = n.sent)
    (h7 : n'.held = n.held) : SameClient n n' ∧ HeldSub n n' :=
  ⟨⟨h1, h5, h6⟩, fun k hk => ⟨h7 ▸ hk, by rw [h7]⟩⟩

theorem mc_interp_step (codec : Codec.Bytes Message)
    (f : CoreReqImplementation.Node → CoreReqImplementation.Node)
    (F : AbstractCoreReq.Node → AbstractCoreReq.Node)
    (n n2 : CoreReqImplementation.Node) (A : AbstractCoreReq.Node)
    (hf : ∀ m, interpretNodeHelper codec (f m) =
      F (interpretNodeHelper codec m) ∧ SameClient m (f m) ∧ HeldSub m (f m))
    (h2 : interpretNodeHelper codec n2 = A)
    (h3 : SameClient n n2 ∧ HeldSub n n2) :
    interpretNodeHelper codec (f n2) = F A ∧ SameClient n (f n2) ∧
      HeldSub n (f n2) := by
  obtain ⟨e1, e2⟩ := hf n2
  exact ⟨by rw [e1, h2], mc_same_held_trans _ _ _ h3 e2⟩

theorem mc_allocation_eq (codec : Codec.Bytes Message)
    (n : CoreReqImplementation.Node) (s : NodeID) :
    AbstractCoreReq.allocation (interpretNodeHelper codec n) s =
      CoreReqImplementation.allocation n s := by
  simp
    only [AbstractCoreReq.allocation, CoreReqImplementation.allocation,
    interpretNodeHelper]
  exact NatMap.dite_mem_toMap _ _ _

theorem interp_releaseKey
    (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (key : Key) :
    interpretNodeHelper codec (CoreReqImplementation.releaseKey node key) =
      AbstractCoreReq.releaseKey (interpretNodeHelper codec node) key ∧
    SameClient node (CoreReqImplementation.releaseKey node key) ∧
    HeldSub node (CoreReqImplementation.releaseKey node key) := by
  refine ⟨?_, ?_⟩
  · unfold CoreReqImplementation.releaseKey AbstractCoreReq.releaseKey
    by_cases hk : key ∈ node.held <;>
      simp [CoreReqImplementation.Node.arrivals_eq, interpretNodeHelper, hk, remove_eq,
          ← mc_allocation_eq codec]
  · unfold CoreReqImplementation.releaseKey
    by_cases hk : key ∈ node.held
    · simp only [hk, ↓reduceIte]
      refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
      intro k hk'
      simp only [KeyMap.mem_erase] at hk'
      refine ⟨hk'.2, ?_⟩
      simp only [KeyMap.get!_eq, KeyMap.get?_erase_of_ne _ _ _ hk'.1]
    · simp only [hk, ↓reduceIte]
      exact mc_same_held_refl node

theorem interp_release (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (keys : List Key) :
    interpretNodeHelper codec (CoreReqImplementation.release node keys) =
      AbstractCoreReq.release (interpretNodeHelper codec node) keys ∧
    SameClient node (CoreReqImplementation.release node keys) ∧
    HeldSub node (CoreReqImplementation.release node keys) := by
  induction hn :
      keys.length using Nat.strong_induction_on generalizing keys node with
  | _ n ih =>
    rw [CoreReqImplementation.release, AbstractCoreReq.release]
    by_cases h : keys.length = 0
    · simp only [h, ↓reduceDIte]
      exact ⟨by simp, mc_same_held_refl node⟩
    · simp only [h, ↓reduceDIte]
      exact mc_interp_step codec
        (fun m => CoreReqImplementation.release m (keys.drop 1))
        (fun a => AbstractCoreReq.release a (keys.drop 1)) node _ _
        (fun m => ih _ (by simp; omega) m _ rfl)
          (interp_releaseKey codec node _).1
        (interp_releaseKey codec node _).2

theorem interp_unflight (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (slot : SeqNum)
    (okey : List Key) : interpretNodeHelper codec
      (CoreReqImplementation.unflight node slot okey) =
      AbstractCoreReq.unflight (interpretNodeHelper codec node) slot okey ∧
    SameClient node (CoreReqImplementation.unflight node slot okey) ∧
    HeldSub node (CoreReqImplementation.unflight node slot okey) :=
  ⟨by simp [CoreReqImplementation.Node.arrivals_eq, interpretNodeHelper, CoreReqImplementation.unflight,
      AbstractCoreReq.unflight], mc_same_heldOf _ _ rfl rfl rfl rfl⟩

theorem interp_mark (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (marks : List (SeqNum × Option Key)) :
    interpretNodeHelper codec (CoreReqImplementation.mark node marks) =
      AbstractCoreReq.mark (interpretNodeHelper codec node) marks ∧
    SameClient node (CoreReqImplementation.mark node marks) ∧
    HeldSub node (CoreReqImplementation.mark node marks) := by
  induction hn :
      marks.length using Nat.strong_induction_on generalizing marks node with
  | _ n ih =>
    rw [CoreReqImplementation.mark, AbstractCoreReq.mark]
    by_cases h : marks.length = 0
    · simp only [h, ↓reduceDIte]
      exact ⟨by simp, mc_same_held_refl node⟩
    · simp only [h, ↓reduceDIte]
      rcases hm : marks[0]'(by omega) with ⟨slot, okey⟩
      apply mc_interp_step codec
        (fun m => CoreReqImplementation.mark m (marks.drop 1))
        (fun a => AbstractCoreReq.mark a (marks.drop 1)) node _ _
        (fun m => ih _ (by simp; omega) m _ rfl)
      · rcases okey with _ | k
        · simp [CoreReqImplementation.Node.arrivals_eq, interpretNodeHelper]
        · by_cases hk : k ∈ node.held
          · have : node.held.contains k = true :=
                (KeyMap.mem_iff_contains _ _).1 hk
            simp [CoreReqImplementation.Node.arrivals_eq, interpretNodeHelper, hk, this]
          · have : node.held.contains k = false := by
              rw [KeyMap.mem_iff_contains] at hk; simpa using hk
            simp [CoreReqImplementation.Node.arrivals_eq, interpretNodeHelper, hk, this]
      · split <;> exact mc_same_heldOf _ _ rfl rfl rfl rfl

theorem interp_adopt (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (cert : Option (Nat × ViewProof)) (now : Time) :
    interpretNodeHelper codec (CoreReqImplementation.adopt node cert now) =
      AbstractCoreReq.adopt (interpretNodeHelper codec node) cert now ∧
    SameClient node (CoreReqImplementation.adopt node cert now) ∧
    HeldSub node (CoreReqImplementation.adopt node cert now) ∧
    ((CoreReqImplementation.adopt node cert now).held = node.held ∧
      (CoreReqImplementation.adopt node cert now).arrivals =
        node.arrivals) := by
  have hs : SameClient node (CoreReqImplementation.adopt node cert now) ∧
      HeldSub node (CoreReqImplementation.adopt node cert now) := by
    unfold CoreReqImplementation.adopt
    split <;> exact mc_same_heldOf _ _ rfl rfl rfl rfl
  refine ⟨?_, hs.1, hs.2, ?_⟩
  · unfold CoreReqImplementation.adopt AbstractCoreReq.adopt
    rcases cert with _ | ⟨e, c⟩
    · simp
    · by_cases he :
          e > node.epoch <;> simp [CoreReqImplementation.Node.arrivals_eq, interpretNodeHelper, he]
  · unfold CoreReqImplementation.adopt
    split <;> exact ⟨rfl, rfl⟩

theorem interp_track (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (entered : Option (SeqNum × Nat))
    (voting : Option Nat) : interpretNodeHelper codec
      (CoreReqImplementation.track node entered voting) =
      AbstractCoreReq.track (interpretNodeHelper codec node)
        entered voting ∧
    SameClient node (CoreReqImplementation.track node entered voting) ∧
    HeldSub node (CoreReqImplementation.track node entered voting) := by
  refine ⟨?_, ?_⟩
  · unfold CoreReqImplementation.track AbstractCoreReq.track
    rcases entered with _ | ⟨s, e⟩ <;> rcases voting with _ | v <;>
      simp [CoreReqImplementation.Node.arrivals_eq, interpretNodeHelper] <;> split_ifs <;> simp
  · unfold CoreReqImplementation.track
    rcases entered with _ | ⟨s, e⟩ <;> rcases voting with _ | v <;>
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_and,
                                                               Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some, decide_eq_true_eq] <;>
      (try by_cases he : e > node.top) <;> (try simp only [he, ↓reduceIte]) <;>
      (try split) <;> exact mc_same_heldOf _ _ rfl rfl rfl rfl

theorem raise_frame (node : CoreReqImplementation.Node)
    (c : Option (SeqNum × Runtime.Message)) :
    CoreReqImplementation.raise node c =
      { node with wm := (CoreReqImplementation.raise node c).wm,
                  wmcert := (CoreReqImplementation.raise node c).wmcert } := by
  unfold CoreReqImplementation.raise
  rcases c with _ | ⟨k, cert⟩
  · rfl
  · by_cases h : k > node.wm <;> simp only [h, ↓reduceIte]

@[simp] theorem raise_none (node : CoreReqImplementation.Node) :
    CoreReqImplementation.raise node none = node := rfl

theorem raise_wm_ge (node : CoreReqImplementation.Node)
    (c : Option (SeqNum × Runtime.Message)) :
    (CoreReqImplementation.raise node c).wm ≥ node.wm := by
  unfold CoreReqImplementation.raise
  rcases c with _ | ⟨k, cert⟩
  · exact Nat.le_refl _
  · dsimp only
    by_cases h : k > node.wm
    · rw [ite_eq_left h]; exact Nat.le_of_lt h
    · rw [ite_eq_right h]

theorem raise_wm_some_ge (node : CoreReqImplementation.Node) (k : SeqNum)
    (cert : Runtime.Message) :
    (CoreReqImplementation.raise node (some (k, cert))).wm ≥ k := by
  unfold CoreReqImplementation.raise
  dsimp only
  by_cases h : k > node.wm
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact Nat.le_of_not_lt h

theorem raise_wm_eq (node : CoreReqImplementation.Node)
    (c : Option (SeqNum × Runtime.Message)) :
    ((CoreReqImplementation.raise node c).wm,
        (CoreReqImplementation.raise node c).wmcert) =
      (match c with
        | some (k, cert) => if k > node.wm then (k, cert) else (node.wm, node.wmcert)
        | none => (node.wm, node.wmcert)) := by
  unfold CoreReqImplementation.raise
  rcases c with _ | ⟨k, cert⟩
  · rfl
  · by_cases h : k > node.wm <;> simp only [h, ↓reduceIte]

theorem interp_raise (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (c : Option (SeqNum × Runtime.Message)) :
    interpretNodeHelper codec (CoreReqImplementation.raise node c) =
      AbstractCoreReq.raise (interpretNodeHelper codec node) c ∧
    SameClient node (CoreReqImplementation.raise node c) ∧
    HeldSub node (CoreReqImplementation.raise node c) := by
  unfold CoreReqImplementation.raise AbstractCoreReq.raise
  rcases c with _ | ⟨k, cert⟩
  · exact ⟨rfl, mc_same_held_refl node⟩
  · dsimp only
    by_cases h : k > node.wm
    · have h' : k > (interpretNodeHelper codec node).wm := h
      rw [ite_eq_left h, ite_eq_left h']
      exact ⟨rfl, mc_same_heldOf _ _ rfl rfl rfl rfl⟩
    · have h' : ¬ k > (interpretNodeHelper codec node).wm := h
      rw [ite_eq_right h, ite_eq_right h']
      exact ⟨rfl, mc_same_held_refl node⟩

theorem interp_overdue (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (params : AbstractCoreReq.Parameters)
    (size : NodeID) (expected : CoreAPI.ExpectedQ) (time : Time)
    (h : node.params.vduration = params.vduration ∧ node.params.size = size) :
    (CoreReqImplementation.overdue node expected time = true ↔
      AbstractCoreReq.Overdue (interpretNodeHelper codec node) params size
        expected time) := by
  obtain ⟨h1, h2⟩ := h
  simp only [CoreReqImplementation.overdue, AbstractCoreReq.Overdue,
    CoreReqImplementation.bound, AbstractCoreReq.bound,
      interpretNodeHelper, h1, h2]
  rw [KeyMap.any_toList]
  constructor
  · rintro ⟨key, v, hg, hp⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    obtain ⟨⟨hs, he⟩, hlt⟩ := hp
    refine ⟨key, ⟨(KeyMap.mem_toMap _ _).2
        (by simp [KeyMap.mem_iff_get?_isSome, hg]),
      (KeyMap.mem_toMap _ _).2 ((KeyMap.mem_iff_contains _ _).2 hs)⟩, he, ?_⟩
    rwa [Dafny.Map.get_eq_get!, KeyMap.get!_toMap]
  · rintro ⟨key, ⟨hk, hs⟩, he, hlt⟩
    rw [KeyMap.mem_toMap] at hk hs
    rw [Dafny.Map.get_eq_get!, KeyMap.get!_toMap] at hlt
    refine ⟨key, (node.held.get! key), KeyMap.get?_eq_some_get! _ _ hk, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨(KeyMap.mem_iff_contains _ _).1 hs, he⟩, hlt⟩

theorem mc_interp_epoch (codec : Codec.Bytes Message)
    (n : CoreReqImplementation.Node) :
    (interpretNodeHelper codec n).epoch = n.epoch ∧
      (interpretNodeHelper codec n).suspected = n.suspected := ⟨rfl, rfl⟩

theorem interp_suspect (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (params : AbstractCoreReq.Parameters)
    (size : NodeID) (expected : CoreAPI.ExpectedQ) (time : Time)
    (h : node.params.vduration = params.vduration ∧ node.params.size = size) :
    interpretNodeHelper codec
      (CoreReqImplementation.suspect node expected time) =
      AbstractCoreReq.suspect (interpretNodeHelper codec node) params size
        expected time := by
  have hiff := interp_overdue codec node params size expected time h
  unfold CoreReqImplementation.suspect AbstractCoreReq.suspect
  simp only [(mc_interp_epoch codec node).1, (mc_interp_epoch codec node).2]
  by_cases hc : CoreReqImplementation.overdue node expected time = true ∧
      node.epoch + 1 > node.suspected
  · have hc1 : (CoreReqImplementation.overdue node expected time &&
        decide (node.epoch + 1 > node.suspected)) = true := by simp [hc.1, hc.2]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc1),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hiff.1 hc.1, hc.2⟩)]
    rfl
  · have hc1 : ¬ (CoreReqImplementation.overdue node expected time &&
        decide (node.epoch + 1 > node.suspected)) = true := by simpa using hc
    have hc2 :
        ¬ (AbstractCoreReq.Overdue (interpretNodeHelper codec node) params
        size expected time ∧ node.epoch + 1 > node.suspected) :=
          fun hh => hc ⟨hiff.2 hh.1, hh.2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _
        _ (eq_false hc2)]

theorem suspect_fields (node : CoreReqImplementation.Node)
    (expected : CoreAPI.ExpectedQ) (time : Time) :
    CoreReqImplementation.suspect node expected time =
      { node with suspected := (CoreReqImplementation.suspect node expected
                   time).suspected } := by
  unfold CoreReqImplementation.suspect
  split <;> rfl

theorem mc_learn_cases (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) (now : Time) :
    CoreReqImplementation.learn codec node rt now = node ∨
      ∃ c, CoreReqImplementation.learn codec node rt now =
        CoreReqImplementation.adopt node (some c) now := by
  unfold CoreReqImplementation.learn
  split
  · dsimp only
    split
    · split
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem mc_learn_same (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) (now : Time) :
    let n := CoreReqImplementation.learn codec node rt now
    SameClient node n ∧ HeldSub node n ∧
      (n.held = node.held ∧ n.arrivals = node.arrivals) := by
  rcases mc_learn_cases codec node rt now with h | ⟨c, h⟩
  · simp only [h]
    exact ⟨(mc_same_held_refl node).1,
        (mc_same_held_refl node).2, by simp, by simp⟩
  · simp only [h]
    exact (interp_adopt codec node (some c) now).2

theorem interp_learn {Nonce : Type}
    (codec : Codec.Bytes Message)
    (pcall : AbstractCoreReq.PrivateCall)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature)
    (atr : AbstractCoreReq.Transition Nonce) (now : Time)
    (h1 : pcall.epochcert = AbstractCoreReq.epochCertOf codec)
    (h2 : match atr.base with | .local_ _ ctx _ => ctx =
                               rt.ctx | .global _ => False) :
    interpretNodeHelper codec
      (CoreReqImplementation.learn codec node rt now) =
      AbstractCoreReq.learn pcall (interpretNodeHelper codec node)
        atr rt.evt now ∧
    SameClient node (CoreReqImplementation.learn codec node rt now) ∧
    HeldSub node (CoreReqImplementation.learn codec node rt now) ∧
    ((CoreReqImplementation.learn codec node rt now).held = node.held ∧
      (CoreReqImplementation.learn codec node rt now).arrivals =
        node.arrivals) := by
  refine ⟨?_, mc_learn_same codec node rt now⟩
  rcases atr with ⟨⟨g⟩ | ⟨d, ctx, l⟩, ab⟩
  · simp at h2
  · simp only at h2
    rcases rt with ⟨sys, env, rctx, evt⟩
    simp only at h2
    subst h2
    unfold CoreReqImplementation.learn AbstractCoreReq.learn
        AbstractCoreReq.LearnOk
    rcases evt with _ | _ | ⟨m, s⟩
    · simp
    · simp
    · simp only [h1, AbstractCoreReq.epochCertOf]
      rcases codec.dec m with _ | ⟨⟨e, c⟩ | _⟩ <;> try simp
      simp only [(mc_interp_epoch codec node).1]
      by_cases hc : node.epoch < e ∧ ctx.checkEpoch e c () = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _
            _ (eq_true hc)]
        exact (interp_adopt codec node (some (e, c)) now).1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false
            _ _ (eq_false hc)]

theorem learn_fields (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) (now : Time) :
    let n := CoreReqImplementation.learn codec node rt now
    n.held = node.held ∧ n.arrivals = node.arrivals ∧ n.params = node.params ∧
    SameClient node n ∧
    (∀ key, key ∈ node.since → key ∈ n.since) ∧
    n.suspected = node.suspected := by
  intro n
  have hs := mc_learn_same codec node rt now
  refine ⟨hs.2.2.1, hs.2.2.2, hs.1.1, hs.1, ?_⟩
  rcases mc_learn_cases codec node rt now with h | ⟨c, h⟩
  · simp only [n, h]
    exact ⟨fun _ hk => hk, by simp⟩
  · simp only [n, h]
    unfold CoreReqImplementation.adopt
    split
    · refine ⟨fun k hk => ?_, by simp⟩
      simpa using hk
    · exact ⟨fun _ hk => hk, by simp⟩

theorem offered_eq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (ctx : CoreReqAPI.Context) (evt : Event) :
    CoreReqImplementation.offered codec evt ctx.incoming ctx.readRequest =
      AbstractCoreReq.offered (privateCall crypto codec) ctx evt := by
  rcases evt with _ | _ | ⟨m, s⟩
  · rfl
  · rfl
  · simp only [CoreReqImplementation.offered, AbstractCoreReq.offered, privateCall,
      AbstractCoreReq.relayOf]
    rcases codec.dec m with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

theorem admits_eq (params : AbstractCoreReq.Parameters)
    (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wf : Runtime.Message → Bool)
    (c : CoreAPI.Candidate)
    (h1 : node.params.issuers = size)
    (h2 : params.capacity = node.params.capacity ∧ params.allotment =
        node.params.allotment) :
    CoreReqImplementation.admits node expected wf c =
      if AbstractCoreReq.AdmitOk params (interpretNodeHelper codec node) size
          expected wf (some c)
      then some (c.key, c.val, c.proof) else none := by
  unfold CoreReqImplementation.admits
  simp only [AbstractCoreReq.AdmitOk, mc_allocation_eq, ← h1, h2.1, h2.2]
  simp only [interpretNodeHelper, KeyMap.mem_toMap]
  by_cases g1 : c.key.1 ≥ node.params.issuers
  · simp [g1]
  by_cases g2 : c.key ∈ node.held
  · simp [g1, g2]
  by_cases g3 : c.key.2 < expected c.key.1
  · simp [g1, g2, g3]
  by_cases g4 : (!wf (ClientValueCodec.decode c.val).pay) = true
  · simp only [Bool.not_eq_true'] at g4
    simp [g1, g2, g3, g4]
  by_cases g5 : node.load ≥ node.params.capacity
  · simp [g1, g2, g3, g4, g5]
  by_cases g6 : CoreReqImplementation.allocation node c.key.1 ≥
      node.params.allotment
  · simp [g1, g2, g3, g4, g5, g6]
  by_cases g7 : (!c.ok ()) = true
  · simp only [Bool.not_eq_true'] at g7
    simp [g1, g2, g3, g4, g5, g6, g7]
  simp only [Bool.not_eq_true', Bool.not_eq_false] at g4 g7
  have hok : c.key.1 < node.params.issuers ∧ c.key ∉ node.held ∧
      c.key.2 ≥ expected c.key.1 ∧
      wf (ClientValueCodec.decode c.val).pay = true ∧
      node.load < node.params.capacity ∧
      CoreReqImplementation.allocation node c.key.1 < node.params.allotment ∧
      c.ok () = true :=
    ⟨Nat.lt_of_not_le g1, g2, Nat.le_of_not_lt g3, g4, Nat.lt_of_not_le g5,
      Nat.lt_of_not_le g6, g7⟩
  simp only [g1, g2, g3, g4, g5, g6, g7, ↓reduceIte, Bool.not_true,
    Bool.false_eq_true]
  simp only [not_false_eq_true, and_true, true_and]
  rw [ite_eq_left ⟨hok.1, hok.2.2.1, hok.2.2.2.2.1, hok.2.2.2.2.2.1⟩]

theorem candidate_eq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (params : AbstractCoreReq.Parameters)
    (node : CoreReqImplementation.Node) (size : NodeID) (evt : Event)
    (ctx : CoreReqAPI.Context)
    (h1 : node.params.issuers = size)
    (h2 : params.capacity = node.params.capacity ∧ params.allotment =
        node.params.allotment) :
    CoreReqImplementation.candidate codec node evt ctx.incoming ctx.readRequest
        ctx.expected ctx.wellformed =
      if AbstractCoreReq.AdmitOk params (interpretNodeHelper codec node) size
          ctx.expected ctx.wellformed
          (AbstractCoreReq.offered (privateCall crypto codec) ctx evt)
      then (AbstractCoreReq.offered (privateCall crypto codec) ctx evt).map
          (fun c => (c.key, c.val, c.proof))
      else none := by
  unfold CoreReqImplementation.candidate
  rw [offered_eq crypto codec ctx evt]
  cases AbstractCoreReq.offered (privateCall crypto codec) ctx evt with
  | none => simp [AbstractCoreReq.AdmitOk]
  | some c =>
    dsimp only
    rw [admits_eq params codec node size ctx.expected ctx.wellformed c h1 h2]
    split <;> simp

def now (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) : Time :=
  if rt.sys.clock () > node.time then rt.sys.clock () else node.time

def admitKey (node : CoreReqImplementation.Node) (key : Key)
    (val : Runtime.Message) (proof : Runtime.Message) (now : Time) :
      CoreReqImplementation.Node :=
  { node with
    held := node.held.insert key (val, proof),
    rarrivals := key :: node.rarrivals,
    since := node.since.insert key now,
    load := node.load + 1,
    allocation := node.allocation.insert key.1
        (CoreReqImplementation.allocation node key.1 + 1) }

theorem admit_some (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    let c := CoreReqImplementation.candidate codec node rt.evt rt.ctx.incoming
      rt.ctx.readRequest rt.ctx.expected rt.ctx.wellformed
    (c.isNone = true → CoreReqImplementation.admit_ codec node rt = node) ∧
    (c.isSome = true → CoreReqImplementation.admit_ codec node rt =
        admitKey node c.get!.1 c.get!.2.1 c.get!.2.2 (now node rt)) := by
  dsimp only
  unfold CoreReqImplementation.admit_
  dsimp only
  cases CoreReqImplementation.candidate codec node rt.evt rt.ctx.incoming
    rt.ctx.readRequest rt.ctx.expected rt.ctx.wellformed with
  | none => simp
  | some v =>
    obtain ⟨k, val, pr⟩ := v
    simp [admitKey, now]

theorem interp_admitKey (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (key : Key) (val : Runtime.Message)
    (proof : Runtime.Message) (now : Time) :
    let a := interpretNodeHelper codec node
    interpretNodeHelper codec (admitKey node key val proof now) =
      { a with
        held := a.held.insert key (val, proof),
        arrivals := a.arrivals ++ [key],
        since := a.since.insert key now,
        load := a.load + 1,
        allocation := a.allocation.insert key.1
            (AbstractCoreReq.allocation a key.1 + 1) } := by
  simp [CoreReqImplementation.Node.arrivals_eq, admitKey, interpretNodeHelper, ← mc_allocation_eq codec node]

theorem interp_admit {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (params : AbstractCoreReq.Parameters)
    (node : CoreReqImplementation.Node) (size : NodeID)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature)
    (h1 : node.params.issuers = size)
    (h2 : params.capacity = node.params.capacity ∧ params.allotment =
        node.params.allotment) :
    interpretNodeHelper codec (CoreReqImplementation.admit_ codec node rt) =
      AbstractCoreReq.admit_ params (interpretNodeHelper codec node) size
        rt.ctx.expected rt.ctx.wellformed
        (AbstractCoreReq.offered (privateCall crypto codec) rt.ctx rt.evt)
          (if rt.sys.clock () > node.time then rt.sys.clock () else node.time) ∧
    SameClient node (CoreReqImplementation.admit_ codec node rt) ∧
    (∀ key, key ∈ (CoreReqImplementation.admit_ codec node rt).held →
      (key ∈ node.held ∧
        (CoreReqImplementation.admit_ codec node rt).held.get! key =
          node.held.get! key) ∨
      (∃ c, AbstractCoreReq.offered (privateCall crypto codec) rt.ctx rt.evt =
          some c ∧ c.key = key ∧
        (CoreReqImplementation.admit_ codec node rt).held.get! key =
          (c.val, c.proof))) := by
  have hce := candidate_eq crypto codec params node size rt.evt rt.ctx h1 h2
  have has := admit_some codec node rt
  dsimp only at has
  by_cases hok : AbstractCoreReq.AdmitOk params (interpretNodeHelper codec node)
      size rt.ctx.expected rt.ctx.wellformed
      (AbstractCoreReq.offered (privateCall crypto codec) rt.ctx rt.evt)
  · rw [ite_eq_left hok] at hce
    cases ho : AbstractCoreReq.offered (privateCall crypto codec) rt.ctx rt.evt with
    | none => rw [ho] at hok; exact hok.elim
    | some c =>
      rw [ho] at hce hok
      simp only [Option.map_some] at hce
      have hA := has.2 (by simp [hce])
      rw [hce] at hA
      simp only [Option.get!_some] at hA
      rw [hA]
      refine ⟨?_, ⟨rfl, rfl, rfl⟩, ?_⟩
      · rw [interp_admitKey codec node c.key c.val c.proof _]
        unfold AbstractCoreReq.admit_
        rw [ite_eq_left hok]
        rfl
      · intro k hk
        by_cases hke : k = c.key
        · right
          subst hke
          exact ⟨c, rfl, rfl, by simp [admitKey, KeyMap.get!_eq]⟩
        · left
          simp only [admitKey, KeyMap.mem_insert, hke, false_or] at hk
          exact ⟨hk, by
            simp [admitKey, KeyMap.get!_eq,
                KeyMap.get?_insert_of_ne _ _ _ _ hke]⟩
  · rw [ite_eq_right hok] at hce
    have hA := has.1 (by simp [hce])
    rw [hA]
    refine ⟨?_, (mc_same_held_refl node).1, fun k hk => Or.inl ⟨hk, rfl⟩⟩
    unfold AbstractCoreReq.admit_
    rw [ite_eq_right hok]

theorem admit_shape (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) :
    let node' := CoreReqImplementation.admit_ codec node rt
    node'.params = node.params ∧ node'.epoch = node.epoch ∧
      node'.ecert = node.ecert ∧
    node'.suspected = node.suspected ∧
    node'.inflight = node.inflight ∧ node'.proposed = node.proposed ∧
    (∀ key, key ∈ node.held → key ∈ node'.held ∧ node'.held.get! key =
        node.held.get! key) ∧
    (∀ key, key ∈ node.since ∧ key ∈ node.held →
      key ∈ node'.since ∧ node'.since.get! key = node.since.get! key) ∧
    (∀ key, key ∈ node'.held ∧ key ∉ node.held → key ∈ node'.since ∧
      node'.since.get! key =
        (if rt.sys.clock () > node.time then rt.sys.clock () else node.time) ∧
      key ∈ node'.arrivals ∧ key.1 < node.params.issuers) ∧
    (∀ key, key ∈ node.arrivals → key ∈ node'.arrivals) ∧
    (∀ key, key ∈ node.since → key ∈ node'.since) := by
  intro node'
  have hn : node' = CoreReqImplementation.admit_ codec node rt := rfl
  clear_value node'
  have has := admit_some codec node rt
  dsimp only at has
  have hcand : CoreReqImplementation.candidate codec node rt.evt rt.ctx.incoming
      rt.ctx.readRequest rt.ctx.expected rt.ctx.wellformed = none ∨
      ∃ key val proof, key ∉ node.held ∧ key.1 < node.params.issuers ∧
        CoreReqImplementation.candidate codec node rt.evt rt.ctx.incoming
          rt.ctx.readRequest rt.ctx.expected rt.ctx.wellformed =
          some (key, val, proof) := by
    unfold CoreReqImplementation.candidate
    cases CoreReqImplementation.offered codec rt.evt rt.ctx.incoming
        rt.ctx.readRequest with
    | none => exact Or.inl rfl
    | some c =>
      dsimp only
      unfold CoreReqImplementation.admits
      dsimp only
      by_cases g1 : c.key.1 ≥ node.params.issuers
      · left; simp [g1]
      by_cases g2 : c.key ∈ node.held
      · left; simp [g1, g2]
      simp only [g1, g2, ↓reduceIte]
      split_ifs <;> first
        | exact Or.inl rfl
        | exact Or.inr ⟨c.key, c.val, c.proof, g2, Nat.lt_of_not_le g1, rfl⟩
  rcases hcand with hc | ⟨key, val, proof, hk, hsrc, hc⟩
  · rw [has.1 (by simp [hc])] at hn
    subst hn
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun k hk => ⟨hk, rfl⟩,
      fun k hk => ⟨hk.1, rfl⟩, fun k hk => absurd hk.1 hk.2, fun k hk =>
        hk, fun k hk => hk⟩
  · rw [has.2 (by simp [hc])] at hn
    simp only [hc, Option.get!_some] at hn
    subst hn
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk'
      have hne : k ≠ key := fun hh => hk (hh ▸ hk')
      exact ⟨by simp [admitKey, hk'], by
        simp [admitKey, KeyMap.get!_eq,
                 KeyMap.get?_insert_of_ne _ _ _ _ hne]⟩
    · intro k ⟨_, hk'⟩
      have hne : k ≠ key := fun hh => hk (hh ▸ hk')
      exact ⟨by simp [admitKey, *], by
        simp [admitKey, KeyMap.get!_eq,
                 KeyMap.get?_insert_of_ne _ _ _ _ hne]⟩
    · intro k ⟨hk1, hk2⟩
      have hke : k = key := by
        simp only [admitKey, KeyMap.mem_insert] at hk1
        rcases hk1 with hh | hh
        · exact hh
        · exact absurd hh hk2
      subst hke
      simp [CoreReqImplementation.Node.arrivals_eq, admitKey, now, KeyMap.get!_eq, hsrc]
    · intro k hk'
      simp only [CoreReqImplementation.Node.arrivals_eq] at hk'
      simp [admitKey, CoreReqImplementation.Node.arrivals_eq, hk']
    · intro k hk'
      simp [admitKey, hk']

theorem admit_sent (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    (CoreReqImplementation.admit_ codec node rt).sent = node.sent := by
  have has := admit_some codec node rt
  dsimp only at has
  cases hc : CoreReqImplementation.candidate codec node rt.evt rt.ctx.incoming
    rt.ctx.readRequest rt.ctx.expected rt.ctx.wellformed with
  | none => rw [has.1 (by simp [hc])]
  | some v => rw [has.2 (by simp [hc])]; rfl

theorem admitting_eq (codec : Codec.Bytes Message)
    (params : AbstractCoreReq.Parameters)
    (node : CoreReqImplementation.Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wf : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate)
    (h1 : node.params.issuers = size)
    (h2 : params.capacity = node.params.capacity ∧ params.allotment =
        node.params.allotment) :
    CoreReqImplementation.admitting node expected wf oc =
      AbstractCoreReq.admitting params (interpretNodeHelper codec node) size
        expected wf oc := by
  unfold CoreReqImplementation.admitting AbstractCoreReq.admitting
  cases oc with
  | none => simp [AbstractCoreReq.AdmitOk]
  | some c =>
    dsimp only
    rw [admits_eq params codec node size expected wf c h1 h2]
    by_cases hok : AbstractCoreReq.AdmitOk params (interpretNodeHelper codec node)
        size expected wf (some c)
    · simp only [ite_eq_left hok, beq_iff_eq]
    · simp only [ite_eq_right hok]

theorem mc_interp_fields (codec : Codec.Bytes Message)
    (n : CoreReqImplementation.Node) :
    (interpretNodeHelper codec n).arrivals = n.arrivals ∧
      (interpretNodeHelper codec n).held = n.held.toMap ∧
      (interpretNodeHelper codec n).inflight = n.inflight.toMap :=
  ⟨rfl, rfl, rfl⟩

theorem proposables_eq (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (expected : CoreAPI.ExpectedQ) (i : Nat) :
    CoreReqImplementation.proposables node expected i =
      AbstractCoreReq.proposables (interpretNodeHelper codec node)
        expected i := by
  induction hn :
      node.arrivals.length - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rw [CoreReqImplementation.proposables, AbstractCoreReq.proposables]
    simp only [(mc_interp_fields codec node).1,
      (mc_interp_fields codec node).2.1, (mc_interp_fields codec node).2.2,
      KeyMap.mem_toMap]
    by_cases hi : i ≥ node.arrivals.length
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      by_cases hk : node.arrivals[i] ∈ node.held ∧
          node.arrivals[i] ∉ node.inflight ∧
          node.arrivals[i].2 = expected node.arrivals[i].1
      · have hb : (node.held.contains node.arrivals[i] &&
            !node.inflight.contains node.arrivals[i] &&
            node.arrivals[i].2 == expected node.arrivals[i].1) = true := by
          have h1 := (KeyMap.mem_iff_contains _ _).1 hk.1
          have h2 : node.inflight.contains node.arrivals[i] = false := by
            simpa [KeyMap.mem_iff_contains] using hk.2.1
          simp [h1, h2, hk.2.2]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hb),
          dite_eq_left_of_eq_true (eq_true hk), Dafny.Map.get_eq_get!,
          KeyMap.get!_toMap, ih (n - 1) (by omega) (i + 1) (by omega)]
      · have hb : ¬ (node.held.contains node.arrivals[i] &&
            !node.inflight.contains node.arrivals[i] &&
            node.arrivals[i].2 == expected node.arrivals[i].1) = true := by
          intro hb'
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb'
          exact hk ⟨(KeyMap.mem_iff_contains _ _).2 hb'.1.1,
            by rw [KeyMap.mem_iff_contains]; simp [hb'.1.2], hb'.2⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hb),
            dite_eq_right_of_eq_false (eq_false hk)]
        exact ih (n - 1) (by omega) (i + 1) (by omega)

theorem staleKeys_eq (keys : List Key) (l : CoreAPI.ExpectedQ) :
    CoreReqImplementation.staleKeys keys l =
      AbstractCoreReq.staleKeys keys l := by
  induction hn :
      keys.length using Nat.strong_induction_on generalizing keys with
  | _ n ih =>
    rw [CoreReqImplementation.staleKeys, AbstractCoreReq.staleKeys]
    by_cases h : keys.length = 0
    · simp [h]
    · simp only [h, ↓reduceDIte]
      rw [ih (keys.drop 1).length (by simp; omega) (keys.drop 1) rfl]

theorem mc_releaseKey_keep (node : CoreReqImplementation.Node) (key : Key) :
    let n := CoreReqImplementation.releaseKey node key
    SameClient node n ∧
    n.epoch = node.epoch ∧ n.ecert = node.ecert ∧ n.suspected = node.suspected ∧
    n.top = node.top ∧ n.slots = node.slots ∧ n.proposed = node.proposed ∧
    HeldSub node n := by
  intro n
  simp only [n]
  unfold CoreReqImplementation.releaseKey
  by_cases hk : key ∈ node.held
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
    refine ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro k hk'
    simp only [KeyMap.mem_erase] at hk'
    refine ⟨hk'.2, ?_⟩
    simp only [KeyMap.get!_eq, KeyMap.get?_erase_of_ne _ _ _ hk'.1]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    exact ⟨(mc_same_held_refl node).1, rfl, rfl, rfl, rfl, rfl, rfl,
      (mc_same_held_refl node).2⟩

theorem mc_release_keep (node : CoreReqImplementation.Node)
    (keys : List Key) :
    let n := CoreReqImplementation.release node keys
    SameClient node n ∧
    n.epoch = node.epoch ∧ n.ecert = node.ecert ∧ n.suspected = node.suspected ∧
    n.top = node.top ∧ n.slots = node.slots ∧ n.proposed = node.proposed ∧
    HeldSub node n := by
  induction hn :
      keys.length using Nat.strong_induction_on generalizing keys node with
  | _ n ih =>
    rw [CoreReqImplementation.release]
    by_cases h : keys.length = 0
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      exact ⟨(mc_same_held_refl node).1, rfl, rfl, rfl, rfl, rfl, rfl,
        (mc_same_held_refl node).2⟩
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a16⟩ :=
        mc_releaseKey_keep node (keys[0]'(by omega))
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b16⟩ := ih _ (by simp; omega)
          (CoreReqImplementation.releaseKey node (keys[0]'(by omega)))
          (keys.drop 1) rfl
      obtain ⟨c1, c2⟩ := mc_same_held_trans _ _ _ ⟨a1, a16⟩ ⟨b1, b16⟩
      exact ⟨c1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
        b6.trans a6, b7.trans a7, c2⟩

theorem release_keep (node : CoreReqImplementation.Node) (keys : List Key) :
    let n := CoreReqImplementation.release node keys
    SameClient node n ∧
    n.epoch = node.epoch ∧ n.ecert = node.ecert ∧ n.suspected = node.suspected ∧
    n.top = node.top ∧ n.slots = node.slots ∧ n.proposed = node.proposed ∧
    HeldSub node n :=
  mc_release_keep node keys

theorem release_awake (node : CoreReqImplementation.Node) (keys : List Key) :
    (CoreReqImplementation.release node keys).awake = node.awake := by
  induction hn :
      keys.length using Nat.strong_induction_on generalizing keys node with
  | _ n ih =>
    rw [CoreReqImplementation.release]
    by_cases h : keys.length = 0
    · rw [dite_eq_left_of_eq_true (eq_true h)]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      rw [ih _ (by simp; omega) _ (keys.drop 1) rfl]
      unfold CoreReqImplementation.releaseKey
      split <;> rfl

theorem release_time (node : CoreReqImplementation.Node) (keys : List Key)
    (t : Time) :
    CoreReqImplementation.release { node with time := t } keys =
      { CoreReqImplementation.release node keys with time := t } := by
  induction hn :
      keys.length using Nat.strong_induction_on generalizing keys node with
  | _ n ih =>
    rw [CoreReqImplementation.release, CoreReqImplementation.release]
    by_cases h : keys.length = 0
    · rw [dite_eq_left_of_eq_true (eq_true h),
          dite_eq_left_of_eq_true (eq_true h)]
    · rw [dite_eq_right_of_eq_false (eq_false h),
          dite_eq_right_of_eq_false (eq_false h)]
      have hk : CoreReqImplementation.releaseKey { node with time := t }
          (keys[0]'(by omega)) =
          { CoreReqImplementation.releaseKey node
              (keys[0]'(by omega)) with time := t } := by
        unfold CoreReqImplementation.releaseKey
            CoreReqImplementation.allocation
        split <;> rfl
      rw [hk]
      exact ih _ (by simp; omega) _ (keys.drop 1) rfl

theorem interp_install (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (inst : Option (SeqNum × CoreAPI.ExpectedQ)) :
    interpretNodeHelper codec (CoreReqImplementation.install node inst) =
      AbstractCoreReq.install (interpretNodeHelper codec node) inst := by
  rcases inst with _ | ⟨num, exp⟩
  · rfl
  · unfold CoreReqImplementation.install AbstractCoreReq.install
    dsimp only
    rw [staleKeys_eq, (interp_release codec _ _).1]
    congr 1
    simp [CoreReqImplementation.Node.arrivals_eq, interpretNodeHelper]

theorem install_fields (node : CoreReqImplementation.Node)
    (inst : Option (SeqNum × CoreAPI.ExpectedQ)) :
    let n := CoreReqImplementation.install node inst
    SameClient node n ∧
    n.epoch = node.epoch ∧ n.ecert = node.ecert ∧ n.suspected = node.suspected ∧
    n.top = node.top ∧ n.slots = node.slots ∧ HeldSub node n ∧
    n.awake = node.awake ∧
    (∀ t, CoreReqImplementation.install { node with time := t } inst =
      { n with time := t }) := by
  intro n
  rcases inst with _ | ⟨num, exp⟩
  · exact ⟨(mc_same_held_refl node).1, rfl, rfl, rfl, rfl, rfl,
      (mc_same_held_refl node).2, rfl, fun t => rfl⟩
  · have hn : n = CoreReqImplementation.release
        { node with
          pmarks := node.pmarks.filterGe num,
          pcount := _, pcount_eq := rfl,
          slots_gt := by
            rw [CoreReqImplementation.DescMarks.toFinset_filterGe]
            exact CoreImplementation.slotsGt_filter node.slots_gt _,
          runs := SlotRuns.clip num node.runs,
          runs_ok := by
            rw [CoreReqImplementation.DescMarks.toFinset_filterGe]
            exact CoreReqImplementation.runsOk_clip node.runs_ok num,
          inflight := node.inflight.filter
              (fun k => decide (node.inflight.get! k ≥ num)) }
        (CoreReqImplementation.staleKeys node.arrivals exp) := rfl
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k16⟩ := release_keep
      { node with
          pmarks := node.pmarks.filterGe num,
          pcount := _, pcount_eq := rfl,
          slots_gt := by
            rw [CoreReqImplementation.DescMarks.toFinset_filterGe]
            exact CoreImplementation.slotsGt_filter node.slots_gt _,
          runs := SlotRuns.clip num node.runs,
          runs_ok := by
            rw [CoreReqImplementation.DescMarks.toFinset_filterGe]
            exact CoreReqImplementation.runsOk_clip node.runs_ok num,
          inflight := node.inflight.filter
              (fun k => decide (node.inflight.get! k ≥ num)) }
        (CoreReqImplementation.staleKeys node.arrivals exp)
    rw [← hn] at k1 k2 k3 k4 k5 k6 k7 k16
    obtain ⟨c1, c2⟩ := mc_same_held_trans node _ n
        (mc_same_heldOf _ _ rfl rfl rfl rfl) ⟨k1, k16⟩
    refine ⟨c1, k2, k3, k4, k5, k6, c2, ?_, fun t => ?_⟩
    · rw [hn]; exact release_awake _ _
    · rw [hn, ← release_time]; rfl

end CoreReqRemoveNetwork
