import Lib4H.HotStuffLogService.LogStep
import Lib4H.HotStuffLogService.InvarChain
import Lib4H.RClients.Invar
import Lib4.ReplicatedLogService.Bad

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace NodeStep

variable {Nonce : Type}

theorem rc_ledger (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (n : AbstractRClients.Node)
    {d : NodeID} {c : RClientsAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ d c l)
    (hl : ∀ t, l ≠ .timeout t) :
    (AbstractRClients.nextNodeLocal pcall crypto S T n).ledger =
      (AbstractRClients.stepped S.extra.params n c).1 := by
  unfold AbstractRClients.nextNodeLocal
  rw [hb]
  cases l with
  | timeout t => exact absurd rfl (hl t)
  | interrupt => rfl
  | message _ _ _ _ => rfl

theorem rc_timeout (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (n : AbstractRClients.Node)
    {d : NodeID} {c : RClientsAPI.Context} {t : Time}
    (hb : T.base = .local_ d c (.timeout t)) :
    AbstractRClients.nextNodeLocal pcall crypto S T n = n := by
  unfold AbstractRClients.nextNodeLocal
  rw [hb]

theorem step_executed_above (wf : Runtime.Message → Bool) (size : Nat)
    (xn : ExecutionLedger.Ledger) (dd : ExecutionLedger.Decision)
    (run : Bool) (k : CoreAPI.Key)
    (h : k ∈ (ExecutionLedger.step wf size 0 xn dd run).2.2) :
    ExecutionLedger.expected (ExecutionLedger.step wf size 0 xn dd run).1
      k.1 > k.2 := by
  cases run with
  | false => simp [ExecutionLedger.step] at h
  | true =>
    exact ReplicatedLogServiceRestriction.executed_above wf size 0
      (ExecutionLedger.record xn dd) (ExecutionLedger.record xn dd).log.size
      (ExecutionLedger.boundary (ExecutionLedger.record xn dd).exec 0
        (ExecutionLedger.record xn dd).log.size) k h

def node2Of (params : AbstractRClients.Parameters) (n : AbstractRClients.Node)
    (c : RClientsAPI.Context) : AbstractRClients.Node :=
  AbstractRClients.unflightDecided
    (AbstractRClients.release n (AbstractRClients.stepped params n c).2.2)
    (c.decided ())

theorem release_iff (params : AbstractRClients.Parameters)
    (n : AbstractRClients.Node) (c : RClientsAPI.Context)
    (hAC : AbstractRClients.AllocCnt params n)
    (hHA : AbstractRClients.HeldAbove n) :
    AbstractRClients.AllocCnt params (node2Of params n c) ∧
    ∀ k, k ∈ (node2Of params n c).held ↔ k ∈ n.held ∧
      k.2 ≥ ExecutionLedger.expected (AbstractRClients.stepped params n c).1
        k.1 := by
  obtain ⟨hA1, hr⟩ := RClientsRemoveNetwork.release_cnt params
    (AbstractRClients.stepped params n c).2.2 n hAC
  have hsame := RClientsRemoveNetwork.unflightDecided_same
    (AbstractRClients.release n (AbstractRClients.stepped params n c).2.2)
    (c.decided ())
  refine ⟨RClientsRemoveNetwork.allocCnt_same params _ _ hA1 hsame, ?_⟩
  intro k
  show k ∈ (AbstractRClients.unflightDecided _ _).held ↔ _
  rw [hsame.1, hr]
  constructor
  · rintro ⟨hk, hne⟩
    refine ⟨hk, ?_⟩
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    exact hne (RClientsRemoveNetwork.step_keys c.wellformed params.issuers 0
      n.ledger (c.record ()) (c.run ()) k.1 k.2 ⟨hHA k hk, hlt⟩)
  · rintro ⟨hk, hge⟩
    refine ⟨hk, fun hex => ?_⟩
    have := step_executed_above c.wellformed params.issuers n.ledger
      (c.record ()) (c.run ()) k hex
    exact absurd hge (Nat.not_le.mpr this)

def kept (n : AbstractRClients.Node) (E : NodeID → Nat) :
    Finset CoreAPI.Key :=
  n.held.keys.filter (fun k => k.2 ≥ E k.1)

theorem admit_iff (params : AbstractRClients.Parameters)
    (n : AbstractRClients.Node) (c : RClientsAPI.Context)
    (hAC : AbstractRClients.AllocCnt params n)
    (hHA : AbstractRClients.HeldAbove n) (x : CoreAPI.Candidate) :
    let E := ExecutionLedger.expected (AbstractRClients.stepped params n c).1
    AbstractRClients.AdmitOk params (node2Of params n c) E c.wellformed
        (some x) ↔
      (x.key.1 < params.issuers ∧ x.key ∉ n.held.keys ∧ x.key.2 ≥ E x.key.1 ∧
        (kept n E).card < params.capacity ∧
        ReplicatedLogServiceAPI.heldOf (kept n E) x.key.1 < params.allotment) ∧
      c.wellformed (ClientValueCodec.decode x.val).pay = true ∧
      x.ok () = true := by
  intro E
  obtain ⟨hA2, h2⟩ := release_iff params n c hAC hHA
  have hkeys : (node2Of params n c).held.keys = kept n E := by
    ext y
    simp only [Dafny.Map.mem_keys, kept, Finset.mem_filter]
    exact h2 y
  obtain ⟨-, hal, hload⟩ := hA2
  have hh : (AbstractRClients.heldOf (node2Of params n c) x.key.1).card =
      ReplicatedLogServiceAPI.heldOf (kept n E) x.key.1 := by
    unfold AbstractRClients.heldOf ReplicatedLogServiceAPI.heldOf
    rw [hkeys]
  simp only [AbstractRClients.AdmitOk]
  rw [hload, hal x.key.1, hkeys, hh]
  constructor
  · rintro ⟨h1, h2', h3, h4, h5, h6, h7⟩
    exact ⟨⟨h1, fun hm => h2' ((h2 x.key).2
      ⟨(Dafny.Map.mem_keys _ _).1 hm, h3⟩), h3, h5, h6⟩, h4, h7⟩
  · rintro ⟨⟨h1, h2', h3, h5, h6⟩, h4, h7⟩
    exact ⟨h1, fun hm => h2' ((Dafny.Map.mem_keys _ _).2 ((h2 x.key).1 hm).1),
      h3, h4, h5, h6, h7⟩

theorem rc_held (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (n : AbstractRClients.Node)
    {d : NodeID} {c : RClientsAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ d c l) (hl : ∀ t, l ≠ .timeout t)
    (hAC : AbstractRClients.AllocCnt S.extra.params n)
    (hHA : AbstractRClients.HeldAbove n) :
    let E := ExecutionLedger.expected
      (AbstractRClients.stepped S.extra.params n c).1
    ∀ k, k ∈ (AbstractRClients.nextNodeLocal pcall crypto S T n).held ↔
      (k ∈ n.held ∧ k.2 ≥ E k.1) ∨
      (∃ x, AbstractRClients.offered pcall c
          (EnumeratedNetwork.transitionEvent crypto T.base) = some x ∧
        AbstractRClients.AdmitOk S.extra.params (node2Of S.extra.params n c) E
          c.wellformed (some x) ∧ k = x.key) := by
  intro E k
  obtain ⟨hA2, h2⟩ := release_iff S.extra.params n c hAC hHA
  have hheld : (AbstractRClients.nextNodeLocal pcall crypto S T n).held =
      (AbstractRClients.admit_ S.extra.params (node2Of S.extra.params n c) E
        c.wellformed (AbstractRClients.offered pcall c
          (EnumeratedNetwork.transitionEvent crypto T.base))).held := by
    unfold AbstractRClients.nextNodeLocal
    rw [hb]
    cases l with
    | timeout t => exact absurd rfl (hl t)
    | interrupt =>
      exact (RClientsRemoveNetwork.mark_same _ _).1
    | message _ _ _ _ =>
      exact (RClientsRemoveNetwork.mark_same _ _).1
  rw [hheld]
  generalize AbstractRClients.offered pcall c
    (EnumeratedNetwork.transitionEvent crypto T.base) = oc
  by_cases hok : AbstractRClients.AdmitOk S.extra.params
      (node2Of S.extra.params n c) E c.wellformed oc
  · cases oc with
    | none => exact absurd hok (by simp [AbstractRClients.AdmitOk])
    | some x =>
      have e : (AbstractRClients.admit_ S.extra.params
          (node2Of S.extra.params n c) E c.wellformed (some x)).held =
          (node2Of S.extra.params n c).held.insert x.key (x.val, x.proof) := by
        simp only [AbstractRClients.admit_, hok, ↓reduceIte]
      rw [e, Dafny.Map.mem_insert, h2]
      constructor
      · rintro (rfl | hk)
        · exact Or.inr ⟨x, rfl, hok, rfl⟩
        · exact Or.inl hk
      · rintro (hk | ⟨y, hy, -, rfl⟩)
        · exact Or.inr hk
        · cases hy; exact Or.inl rfl
  · have e : AbstractRClients.admit_ S.extra.params
        (node2Of S.extra.params n c) E c.wellformed oc =
        node2Of S.extra.params n c := by
      simp only [AbstractRClients.admit_, hok, ↓reduceIte]
    rw [e, h2]
    constructor
    · exact Or.inl
    · rintro (hk | ⟨y, hy, hy', -⟩)
      · exact hk
      · subst hy; exact absurd hy' hok

theorem admitted_new (params : AbstractRClients.Parameters)
    (n : AbstractRClients.Node) (c : RClientsAPI.Context)
    (hAC : AbstractRClients.AllocCnt params n)
    (hHA : AbstractRClients.HeldAbove n) (x : CoreAPI.Candidate)
    (h : AbstractRClients.AdmitOk params (node2Of params n c)
      (ExecutionLedger.expected (AbstractRClients.stepped params n c).1)
      c.wellformed (some x)) :
    x.key ∉ n.held ∧ x.key.2 ≥ ExecutionLedger.expected
      (AbstractRClients.stepped params n c).1 x.key.1 := by
  obtain ⟨⟨-, h2, h3, -⟩, -⟩ := (admit_iff params n c hAC hHA x).1 h
  exact ⟨fun hm => h2 (by simpa using hm), h3⟩

def isMsg (l : EnumeratedNetwork.LocalTransition Nonce) : Bool :=
  match l with
  | .message _ _ _ _ => true
  | _ => false

theorem stepped_eq {M CS P1 P2 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (q : Query)
    (S : AbstractRClients.State)
    (ast : HSLedgerLogService.State (Private P1 P2))
    (atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce)
    {d : NodeID} {trctx : ReplicatedLogServiceAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hatr : atr.base = .local_ d trctx l)
    (n : AbstractRClients.Node)
    (hpar : S.extra.params.toLS = ast.extra.params)
    (hrec : (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto atr.base) q
        trctx.checkRequest).decision =
      HSLedgerLogService.recorded ((interpretPrivateCall wf pcall0) codec) ast d
        (EnumeratedNetwork.transitionEvent crypto atr.base)
        trctx.checkRequest) :
    (AbstractRClients.stepped S.extra.params n
        (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto atr.base) q
          trctx).second).1 =
      HSLedgerLogService.stepped wf ((interpretPrivateCall wf pcall0) codec)
        crypto ast atr { ledger := n.ledger, held := n.held.keys } := by
  set C := (HotStuffLogServiceImplementation.context wf codec
    (EnumeratedNetwork.transitionEvent crypto atr.base) q
    trctx).second with hC
  unfold HSLedgerLogService.stepped AbstractRClients.stepped
  rw [hatr]
  have h1 : C.record () = HSLedgerLogService.recorded
      ((interpretPrivateCall wf pcall0) codec) ast d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d trctx l))
      trctx.checkRequest := by rw [← hatr]; exact hrec
  have h2 : C.run () = isMsg l := by
    show HotStuffLogServiceImplementation.run
      (EnumeratedNetwork.transitionEvent crypto atr.base) = _
    rw [hatr]
    cases l <;> rfl
  have h3 : C.wellformed = wf := rfl
  have h4 : S.extra.params.issuers = ast.extra.params.issuers := by
    rw [← hpar]
  simp only
  rw [h1, h2, h3, h4]
  cases l <;> rfl

theorem rclients_step {M CS P1 P2 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (q : Query)
    (S : AbstractRClients.State) (T : AbstractRClients.Transition Nonce)
    (ast : HSLedgerLogService.State (Private P1 P2))
    (atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce)
    {d : NodeID} {trctx : ReplicatedLogServiceAPI.Context}
    {l l' : EnumeratedNetwork.LocalTransition Nonce}
    (hatr : atr.base = .local_ d trctx l)
    (hT : T.base = .local_ d (HotStuffLogServiceImplementation.context wf codec
      (EnumeratedNetwork.transitionEvent crypto atr.base) q trctx).second l')
    (hl : InvarChain.LStep l' l)
    (n : AbstractRClients.Node)
    (hAC : AbstractRClients.AllocCnt S.extra.params n)
    (hHA : AbstractRClients.HeldAbove n)
    (hpar : S.extra.params.toLS = ast.extra.params)
    (hrec : (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto atr.base) q
        trctx.checkRequest).decision =
      HSLedgerLogService.recorded ((interpretPrivateCall wf pcall0) codec) ast d
        (EnumeratedNetwork.transitionEvent crypto atr.base) trctx.checkRequest)
    (hrel1 : ∀ k, atr.abs.relayed = some k →
      k ∈ (AbstractRClients.nextNodeLocal (clPC pcall0 codec) crypto S T
        n).held ∧ k ∉ n.held)
    (hrel2 : (∃ k, k ∈ (AbstractRClients.nextNodeLocal (clPC pcall0 codec)
        crypto S T n).held ∧ k ∉ n.held) →
      HotStuffLogServiceImplementation.run
        (EnumeratedNetwork.transitionEvent crypto atr.base) = true →
        atr.abs.relayed.isSome = true)
    (hread : ∀ p c, trctx.readRequest p = some c →
      c.proof = p ∧ ReplicatedLogServiceAPI.keyOfVal c.val = c.key ∧
      (c.ok () = true ↔ trctx.checkRequest p () = some c.val)) :
    (({ ledger := (AbstractRClients.nextNodeLocal (clPC pcall0 codec) crypto S T
          n).ledger,
        held := (AbstractRClients.nextNodeLocal (clPC pcall0 codec) crypto S T
          n).held.keys } : HSLedgerLogService.Node)) =
      HSLedgerLogService.nextNodeLocal wf ((interpretPrivateCall wf pcall0)
        codec) crypto ast atr { ledger := n.ledger, held := n.held.keys } := by
  set C := (HotStuffLogServiceImplementation.context wf codec
    (EnumeratedNetwork.transitionEvent crypto atr.base) q
    trctx).second with hC
  by_cases hto : ∃ t, l = .timeout t
  · obtain ⟨t, rfl⟩ := hto
    have hl' : l' = .timeout t := by
      rcases hl with h | ⟨_, _, _, _, _, h⟩
      · exact h
      · cases h
    subst hl'
    rw [rc_timeout _ crypto S T n hT]
    unfold HSLedgerLogService.nextNodeLocal
    rw [hatr]
  have hnt : ∀ t, l ≠ .timeout t := fun t h => hto ⟨t, h⟩
  have hnt' : ∀ t, l' ≠ .timeout t := by
    intro t h; subst h
    rcases hl with h | ⟨h, _⟩
    · exact hnt t h.symm
    · cases h
  have hxl : (AbstractRClients.stepped S.extra.params n C).1 = _ :=
    stepped_eq wf pcall0 crypto codec q S ast atr hatr n hpar hrec
  have hled := rc_ledger (clPC pcall0 codec) crypto S T n hT hnt'
  have hheld := rc_held (clPC pcall0 codec) crypto S T n hT hnt' hAC hHA
  set n' := AbstractRClients.nextNodeLocal (clPC pcall0 codec) crypto S T n
    with hn'
  set E := ExecutionLedger.expected
    (AbstractRClients.stepped S.extra.params n C).1 with hE
  have hpar' : ast.extra.params.issuers = S.extra.params.issuers ∧
      ast.extra.params.capacity = S.extra.params.capacity ∧
      ast.extra.params.allotment = S.extra.params.allotment := by
    rw [← hpar]; exact ⟨rfl, rfl, rfl⟩
  have hroom : ∀ x : CoreAPI.Candidate,
      LedgerLogService.RoomFor ast { ledger := n.ledger, held := n.held.keys }
        (AbstractRClients.stepped S.extra.params n C).1 x.key ↔
      (x.key.1 < S.extra.params.issuers ∧ x.key ∉ n.held.keys ∧
        x.key.2 ≥ E x.key.1 ∧ (kept n E).card < S.extra.params.capacity ∧
        ReplicatedLogServiceAPI.heldOf (kept n E) x.key.1 <
          S.extra.params.allotment) := by
    intro x
    obtain ⟨e1, e2, e3⟩ := hpar'
    unfold LedgerLogService.RoomFor
    rw [e1, e2, e3]
    rfl
  have hnew : ∀ k, k ∈ n'.held → k ∉ n.held →
      ∃ x, AbstractRClients.offered (clPC pcall0 codec) C
          (EnumeratedNetwork.transitionEvent crypto T.base) = some x ∧
        AbstractRClients.AdmitOk S.extra.params (node2Of S.extra.params n C) E
          C.wellformed (some x) ∧ k = x.key := by
    intro k hk hnk
    rcases (hheld k).1 hk with ⟨h, -⟩ | h
    · exact absurd h hnk
    · exact h
  have hfilter : ∀ k, k ∈ n'.held.keys ↔
      ((k ∈ n.held.keys ∧ k.2 ≥ E k.1) ∨
      (∃ x, AbstractRClients.offered (clPC pcall0 codec) C
          (EnumeratedNetwork.transitionEvent crypto T.base) = some x ∧
        AbstractRClients.AdmitOk S.extra.params (node2Of S.extra.params n C) E
          C.wellformed (some x) ∧ k = x.key)) := by
    intro k
    rw [Dafny.Map.mem_keys, hheld k, Dafny.Map.mem_keys]
  unfold HSLedgerLogService.nextNodeLocal
  rw [hatr]
  simp only
  have hevT : EnumeratedNetwork.transitionEvent crypto T.base =
      EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ (Context := RClientsAPI.Context)
          d C l') := by rw [hT]
  cases l with
  | timeout t => exact absurd rfl (hnt t)
  | interrupt =>
    have hl'i : l' = .interrupt := by
      rcases hl with h | ⟨_, _, _, _, _, h⟩
      · exact h
      · cases h
    subst hl'i
    have hoff : AbstractRClients.offered (clPC pcall0 codec) C
        (EnumeratedNetwork.transitionEvent crypto T.base) =
        trctx.incoming () := by
      rw [hevT]
      show C.incoming () = _
      show HotStuffLogServiceImplementation.incoming
        (EnumeratedNetwork.transitionEvent crypto atr.base) trctx () = _
      rw [hatr]
      rfl
    rw [← hxl, hled]
    congr 1
    ext k
    rw [hfilter k, Finset.mem_filter, hoff]
    cases hinc : trctx.incoming () with
    | none =>
      simp only [Finset.union_empty, reduceCtorEq, false_and, exists_false,
        or_false]
      rfl
    | some x =>
      simp only
      have hiff := admit_iff S.extra.params n C hAC hHA x
      by_cases hA : LedgerLogService.AdmitOk wf ast
          { ledger := n.ledger, held := n.held.keys }
          (AbstractRClients.stepped S.extra.params n C).1 x
      · simp only [hA, ↓reduceIte]
        have hA' : AbstractRClients.AdmitOk S.extra.params
            (node2Of S.extra.params n C) E C.wellformed (some x) :=
          hiff.2 ⟨(hroom x).1 hA.1, hA.2.1, hA.2.2⟩
        have hge := (admitted_new S.extra.params n C hAC hHA x hA').2
        simp only [Finset.union_empty, Finset.mem_union, Finset.mem_singleton,
          Option.some.injEq]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨y, rfl, -, rfl⟩)
          · exact ⟨Or.inl h1, h2⟩
          · exact ⟨Or.inr rfl, hge⟩
        · rintro ⟨h1 | rfl, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨x, rfl, hA', rfl⟩
      · simp only [hA, ↓reduceIte]
        simp only [Finset.union_empty, Option.some.injEq]
        constructor
        · rintro (h | ⟨y, rfl, hy, rfl⟩)
          · exact h
          · obtain ⟨h1, h2, h3⟩ := hiff.1 hy
            exact absurd ⟨(hroom x).2 h1, h2, h3⟩ hA
        · exact Or.inl
  | message cr src msg ps =>
    have hoff : ∀ x, AbstractRClients.offered (clPC pcall0 codec) C
        (EnumeratedNetwork.transitionEvent crypto T.base) = some x →
        ∃ p, trctx.readRequest p = some x := by
      intro x hx
      rw [hevT] at hx
      rcases hl with rfl | ⟨rfl, -⟩
      · simp only [EnumeratedNetwork.transitionEvent,
          AbstractRClients.offered] at hx
        split at hx
        · exact ⟨_, hx⟩
        · cases hx
      · have : C.incoming () = some x := hx
        have h0 : HotStuffLogServiceImplementation.incoming
            (EnumeratedNetwork.transitionEvent crypto atr.base) trctx () =
            some x := this
        rw [hatr] at h0
        cases h0
    rw [← hxl, hled]
    congr 1
    ext k
    rw [hfilter k, Finset.mem_filter]
    simp only [Finset.union_empty]
    by_cases hex : ∃ k, k ∈ n'.held ∧ k ∉ n.held
    ·
      obtain ⟨k0, hk0, hnk0⟩ := hex
      obtain ⟨x, hx, hA, rfl⟩ := hnew k0 hk0 hnk0
      have hsome := hrel2 ⟨x.key, hk0, hnk0⟩ (by rw [hatr]; rfl)
      obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨hk1', hnk1⟩ := hrel1 k1 hk1
      obtain ⟨y, hy, hAy, rfl⟩ := hnew k1 hk1' hnk1
      rw [hx] at hy; cases hy
      rw [hk1]
      simp only
      have hge := (admitted_new S.extra.params n C hAC hHA x hA).2
      have hR : LedgerLogService.RelayOk ast trctx
          { ledger := n.ledger, held := n.held.keys }
          (AbstractRClients.stepped S.extra.params n C).1 x.key := by
        obtain ⟨hr1, -, hr3⟩ := (admit_iff S.extra.params n C hAC hHA x).1 hA
        refine ⟨(hroom x).2 hr1, ?_⟩
        obtain ⟨p, hp⟩ := hoff x hx
        obtain ⟨hpp, hkey, hok⟩ := hread p x hp
        exact ⟨p, x.val, hok.1 hr3, hkey⟩
      simp only [hR, ↓reduceIte]
      simp only [Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨z, hz, -, rfl⟩)
        · exact ⟨Or.inl h1, h2⟩
        · rw [hx] at hz; cases hz; exact ⟨Or.inr rfl, hge⟩
      · rintro ⟨h1 | rfl, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨x, hx, hA, rfl⟩
    ·
      have hnone : atr.abs.relayed = none := by
        cases hr : atr.abs.relayed with
        | none => rfl
        | some k =>
          exact absurd ⟨k, hrel1 k hr⟩ hex
      rw [hnone]
      simp only [Finset.union_empty]
      constructor
      · rintro (h | ⟨x, hx, hA, rfl⟩)
        · exact h
        · exact absurd ⟨x.key, (hheld x.key).2 (Or.inr ⟨x, hx, hA, rfl⟩),
            (admitted_new S.extra.params n C hAC hHA x hA).1⟩ hex
      · exact Or.inl

end NodeStep

end HotStuffLogServiceRestriction
