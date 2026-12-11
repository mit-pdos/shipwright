import Lib4.EphemeralLog.Query
import Lib4.EphemeralLog.State

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralLogRestriction

noncomputable def simRtr {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
  let vx := simVertex (M := M) (P := P) (Nonce := Nonce)
  let brtr :=
    ProofBuilder.restrictTransition EphemeralLogImplementation.context crypto
    codec vx.ctx0 qy tr.base
  { base := brtr, abs := tr.abs }

def entrySt {P : Type} (st : State P) (key : SeqNum)
    (h : Dafny.IMap.Mem st.extra key) :
    ProofBuilder.AbstractState (AbstractEphemeralBroadcast.ExtraState P)
      AbstractEphemeralBroadcast.Node :=
  ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra key h,
    ProofBuilder.nodesOverNat st.nodes key⟩

noncomputable def entryTr {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) : AbstractEphemeralBroadcast.Transition P Nonce :=
  let ctx0 := ProofBuilder.treeOverNatContext0
    (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
      (Nonce := Nonce))
  let rtr := simRtr pcall0 cparams crypto codec st tr qy
  let rtr0 := ProofBuilder.wrapTransition crypto codec ctx0 st rtr.base
  JoinNetwork.transitionAt codec { base := rtr0, abs := rtr.abs } key

def HonestQuery {P Nonce : Type} (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) : Prop :=
  match tr.base with
  | .local_ dest _ _ => dest < st.nodes.length ∧
      st.nodes[dest]!.isSome → qy.isSome
  | .global _ => True

theorem honestQuery_some {P Nonce : Type} (st : State P)
    (tr : Transition P Nonce) (q : Query) : HonestQuery st tr (some q) := by
  unfold HonestQuery; split <;> simp

theorem honestQuery_of_some {P Nonce : Type} (st : State P)
    (tr : Transition P Nonce)
    (qy : Option Query) (h : qy.isSome) : HonestQuery st tr qy := by
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 h
  exact honestQuery_some st tr q

theorem simRtr_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (dest : Nat) (ctx : EphemeralLogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (h : tr.base = .local_ dest ctx l) :
    ∃ c, (simRtr pcall0 cparams crypto codec st tr qy).base = .local_ dest c l ∧
      ∀ q, qy = some q →
        c = EphemeralLogImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx := by
  simp only [simRtr, ProofBuilder.restrictTransition, h]
  refine ⟨_, rfl, ?_⟩
  intro q hq
  subst hq
  rfl

theorem simRtr_global {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (h : tr.base = .global g) :
    (simRtr pcall0 cparams crypto codec st tr qy).base = .global g := by
  simp only [simRtr, ProofBuilder.restrictTransition, h]

theorem next_shape {ExtraState ExtraTransition Node Context Nonce : Type}
    (tickOk : ProofBuilder.AbstractState ExtraState Node → Prop)
    (nextExtra : ProofBuilder.AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → ExtraState)
    (nextNode : ProofBuilder.AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (st : ProofBuilder.AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) :
    let st' := ProofBuilder.next tickOk nextExtra nextNode st tr
    (st'.extra = st.extra ∨ st'.extra = nextExtra st tr) ∧
    (match tr.base with
      | .local_ _ _ _ =>
        st'.extra = nextExtra st tr ∧
        st'.nodes = ProofBuilder.nextNodes nextNode st tr
      | .global _ => st'.nodes = st.nodes) := by
  intro st'
  simp only [st', ProofBuilder.next]
  cases h : tr.base with
  | global g => cases g <;> by_cases ht : tickOk st <;> simp [ht]
  | local_ dest ctx l => simp

theorem sim_extra_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P)
    (rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P))
    (key : SeqNum) :
    let trk := JoinNetwork.transitionAt codec
      { base := ProofBuilder.wrapTransition crypto codec
          (ProofBuilder.treeOverNatContext0
              (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
              (Nonce := Nonce))) st rtr.base,
        abs := rtr.abs } key
    (Dafny.IMap.Mem
      (((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto codec
          pcall0) st rtr)
      key ↔ Dafny.IMap.Mem st.extra key) ∧
    (match st.extra key, ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra'
            crypto codec pcall0)
        st rtr key with
      | some e, some e' =>
        (match trk.base with
          | .global .noop => e' = e
          | _ => e' = AbstractEphemeralBroadcast.nextBase
              (pcall0 (JoinProgram.codecAt codec key)) crypto
              (JoinProgram.codecAt codec key)
              ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat
                  st.nodes key⟩ trk)
      | _, _ => True) := by
  intro trk
  have hdef :
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
          codec pcall0) st rtr
      key =
      if h : Dafny.IMap.Mem st.extra key then
        some
          (ProofBuilder.treeOverNatVertexExtraKey
            (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
            (Nonce := Nonce)) crypto codec pcall0 st rtr
            (Dafny.IMap.get st.extra key h) key)
      else none := rfl
  constructor
  · rw [Dafny.IMap.Mem, hdef]
    by_cases h : Dafny.IMap.Mem st.extra key
    · simp only [h, dite_true, Option.isSome_some]
    · simp only [h, dite_false, Option.isSome_none, Bool.false_eq_true]
  · cases he : st.extra key with
    | none => trivial
    | some e =>
      have hm : Dafny.IMap.Mem st.extra key := by simp [Dafny.IMap.Mem, he]
      have hg : Dafny.IMap.get st.extra key hm = e := by
        have := Dafny.IMap.get_eq _ _ hm; rw
            [he] at this; exact (Option.some.inj this).symm
      rw [hdef]
      simp only [hm, dite_true, hg]
      unfold ProofBuilder.treeOverNatVertexExtraKey
      simp only [trk, ProofBuilder.treeOverNatContext0]
      split
      next heq => simp only [heq]
      next x hne =>
        split
        next heq2 => exfalso; exact hne heq2
        · rfl

theorem checkCertificateMonotonic_refl {P : Type}
    (certx : P → ValueCertificate → Option ViewValue)
    (priv : P) : AbstractEphemeralBroadcast.CheckCertificateMonotonic
      certx priv priv :=
  fun _ _ => rfl

theorem checkCertificateMonotonic_ite {P : Type} (certx : P → ValueCertificate →
        Option ViewValue) (priv priv' : P) (c : Prop) [Decidable c]
    (hc : c → AbstractEphemeralBroadcast.CheckCertificateMonotonic
        certx priv priv') :
    AbstractEphemeralBroadcast.CheckCertificateMonotonic certx priv
      (if c then priv' else priv) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact hc h
  · simp only [h, ↓reduceIte]; exact checkCertificateMonotonic_refl _ _

theorem eb_intact_step {P Nonce : Type} (time : Time)
    (extra : AbstractEphemeralBroadcast.ExtraState P)
    (node : AbstractEphemeralBroadcast.Node)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (hr : match trk.base with
      | .local_ _ kctx _ => ¬ kctx.retire ()
      | .global _ => True)
    (hn : ¬ node.retired) :
    ¬ AbstractEphemeralBroadcast.Retiring time trk ∧
    AbstractEphemeralBroadcast.RetireOk node trk := by
  unfold AbstractEphemeralBroadcast.Retiring AbstractEphemeralBroadcast.RetireOk
  rcases hkb :
      trk.base with g | ⟨kdest, kctx, kl⟩ <;> rw [hkb] at hr <;> simp_all

def EntryIntactStep {P Nonce : Type} (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce) : Prop :=
  match trk.base with
  | .local_ dest kctx _ =>
    dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome →
      ¬ kctx.retire () ∧ ¬ stk.nodes[dest]!.get!.retired
  | .global _ => True

theorem entryIntactStep_local {P Nonce : Type}
    (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (hI : EntryIntactStep stk trk)
    (dest : Nat) (ctx : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : trk.base = .local_ dest ctx l)
    (hd : dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome) :
    ¬ ctx.retire () ∧ ¬ stk.nodes[dest]!.get!.retired ∧
    ¬ AbstractEphemeralBroadcast.Retiring stk.time trk ∧
    AbstractEphemeralBroadcast.RetireOk stk.nodes[dest]!.get! trk := by
  unfold EntryIntactStep at hI
  rw [hb] at hI
  obtain ⟨hr, hn⟩ := hI hd
  exact ⟨hr, hn, eb_intact_step stk.time stk.extra _ trk
      (by rw [hb]; exact hr) hn⟩

theorem eb_nextBase_facts {P M Nonce : Type}
    (pcall0 : Codec.Bytes M → AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce) :
    let e' := AbstractEphemeralBroadcast.nextBase (pcall0 codec)
      crypto codec stk trk
    e'.params = stk.extra.params ∧
    (EntryIntactStep stk trk → stk.extra.send.isSome → e'.send =
        stk.extra.send) ∧
    AbstractEphemeralBroadcast.CheckCertificateMonotonic
      (pcall0 codec).certx stk.extra.priv e'.priv := by
  intro e'
  simp only [e', AbstractEphemeralBroadcast.nextBase_old]
  cases hb : trk.base with
  | global g => exact ⟨rfl, fun _ _ => rfl, checkCertificateMonotonic_refl _ _⟩
  | local_ dest ctx l =>
    dsimp only
    split
    · exact ⟨rfl, fun _ _ => rfl, checkCertificateMonotonic_refl _ _⟩
    next hd =>
      unfold AbstractEphemeralBroadcast.nextExtra
      simp only [AbstractEphemeralBroadcast.proxy_old, hb]
      refine ⟨trivial, fun hI hs => ?_, ?_⟩
      · obtain ⟨-, -, hr, -⟩ :=
          entryIntactStep_local stk trk hI dest ctx l hb (not_not.1 hd)
        simp only [AbstractEphemeralBroadcast.nextSend, hs, hr,
          ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
      · exact checkCertificateMonotonic_ite _ _ _ _ (fun h => h.1)

theorem simNext_extra_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (Dafny.IMap.Mem st'.extra key ↔ Dafny.IMap.Mem st.extra key) ∧
    (match st.extra key, st'.extra key with
      | some e, some e' =>
        e' = e ∨
        ∃ trk, e' = AbstractEphemeralBroadcast.nextBase
              (pcall0 (JoinProgram.codecAt codec key)) crypto
              (JoinProgram.codecAt codec key)
              ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat
                  st.nodes key⟩ trk
      | _, _ => True) := by
  intro st'
  have hshape :=
    (next_shape   (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto codec pcall0)
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
    st (simRtr pcall0 cparams crypto codec st tr qy)).1
  rcases hshape with hx | hx
  · have hx' : st'.extra = st.extra := hx
    rw [hx']
    refine ⟨Iff.rfl, ?_⟩
    cases st.extra key <;> simp
  · have hx' : st'.extra =
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
            codec pcall0) st
        (simRtr pcall0 cparams crypto codec st tr qy) := hx
    rw [hx']
    obtain ⟨hm, hk⟩ := sim_extra_key pcall0 cparams crypto codec st
      (simRtr pcall0 cparams crypto codec st tr qy) key
    refine ⟨hm, ?_⟩
    revert hk
    cases st.extra key with
    | none => intro _; trivial
    | some e =>
      cases ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
        codec pcall0) st (simRtr pcall0 cparams crypto codec st tr qy) key with
      | none => intro _; trivial
      | some e' =>
        dsimp only
        split
        · intro h; exact Or.inl h
        · intro h; exact Or.inr ⟨_, h⟩

theorem baseTransitionAt_local {K M C NN : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (dest : Nat) (c : JoinProgram.MapContext K C)
    (l : EnumeratedNetwork.LocalTransition NN) (k : K) :
    match JoinNetwork.baseTransitionAt codec (.local_ dest c l) k with
    | .local_ kdest kctx kl => kdest = dest ∧ kctx = c.kctx k ∧
        (kl = l ∨ kl = .interrupt)
    | .global g => g = .noop := by
  unfold JoinNetwork.baseTransitionAt
  cases l with
  | interrupt =>
    dsimp only
    split_ifs <;> simp
  | timeout time => simp
  | message created src msg presigs =>
    dsimp only
    cases codec.dec msg with
    | none => dsimp only; split_ifs <;> simp
    | some kmsg => dsimp only; split_ifs <;> simp

theorem entryTr_base {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) : (entryTr pcall0 cparams crypto codec st tr qy key).base =
      JoinNetwork.baseTransitionAt codec
        (ProofBuilder.wrapTransition crypto codec
          (ProofBuilder.treeOverNatContext0
              (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
              (Nonce := Nonce))) st
              (simRtr pcall0 cparams crypto codec st tr qy).base) key := rfl

theorem entryTr_base_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (dest : Nat) (ctx : EphemeralLogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (q : Query)
    (h : tr.base = .local_ dest ctx l)
    (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome) (hq : qy = some q) :
    (entryTr pcall0 cparams crypto codec st tr qy key).base =
      JoinNetwork.baseTransitionAt codec
        (.local_ dest (EphemeralLogImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx) l) key := by
  rw [entryTr_base]
  obtain ⟨c, hc, hcq⟩ :=
      simRtr_local pcall0 cparams crypto codec st tr qy dest ctx l h
  rw [hc, ← hcq q hq]
  congr 1
  unfold ProofBuilder.wrapTransition
  have hs : (st.nodes[dest]'hd.1).isSome := by
    have := hd.2; rwa [getElem!_pos st.nodes dest hd.1] at this
  simp only [hd.1, dite_true, hs, ↓reduceIte]
  cases l <;> rfl

theorem entryTr_base_global {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (g : EnumeratedNetwork.GlobalTransition) (h : tr.base = .global g) :
    (entryTr pcall0 cparams crypto codec st tr qy key).base = .global g := by
  rw [entryTr_base, simRtr_global pcall0 cparams crypto codec st tr qy g h]
  rfl

theorem entryTr_local_ctx {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (dest : Nat) (ctx : EphemeralLogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (q : Query)
    (h : tr.base = .local_ dest ctx l)
    (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome) (hq : qy = some q)
    (kdest : Nat) (kctx : EphemeralBroadcastAPI.Context)
    (kl : EnumeratedNetwork.LocalTransition Nonce)
    (hk : (entryTr pcall0 cparams crypto codec st tr qy key).base =
        .local_ kdest kctx kl) : kdest = dest ∧
    kctx = EphemeralLogImplementation.contextMap codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q
      ctx key ∧ (kl = l ∨ kl = .interrupt) := by
  have hb :=
    baseTransitionAt_local codec dest (EphemeralLogImplementation.context codec
    (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx) l key
  rw [← entryTr_base_local pcall0 cparams crypto codec st tr qy key dest ctx l q
      h hd hq, hk] at hb
  exact hb

theorem entry_step_interrupt_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (h2 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => False))
    (h3 : qy.isSome) :
    let trk := entryTr pcall0 cparams crypto codec st tr qy key
    match tr.base, trk.base with
    | .local_ _ ctx _, .local_ _ kctx _ =>
      let ctrl := ctx.interrupt ()
      let ctrlk := kctx.interrupt ()
      (match ctrlk with
        | .send kval kproof kocert =>
          match ctrl with
          | .send num val proof ocert =>
            num = key ∧ proof = kproof ∧ val = kval ∧ ocert = kocert
          | _ => False
        | _ => True) ∧
      (match ctrlk with
        | .wake kproof =>
          match ctrl with
          | .wake num proof => num = key ∧ proof = kproof
          | _ => False
        | _ => True)
    | _, _ => True := by
  intro trk
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h3
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · trivial
  · rw [htb] at h2
    rcases hkb : trk.base with g | ⟨kdest, kctx, kl⟩
    · trivial
    · obtain ⟨-, hkc, -⟩ :=
        entryTr_local_ctx pcall0 cparams crypto codec st tr qy key dest ctx l q
        htb h2 hq kdest kctx kl hkb
      subst hkc
      simp only [EphemeralLogImplementation.contextMap,
          EphemeralLogImplementation.interruptContext]
      cases ctx.interrupt () with
      | send cnum val proof ocert => by_cases hc : cnum = key <;> simp [hc]
      | wake cnum proof => by_cases hc : cnum = key <;> simp [hc]
      | noop => simp

theorem setOf_distinct_aux (xs : List SeqNum)
    (h : ∀ i j : Nat, i < xs.length ∧ j < xs.length ∧ i ≠ j → xs[i]! ≠ xs[j]!) :
    (JoinProgram.setOf_ xs).card = xs.length := by
  unfold JoinProgram.setOf_ Dafny.Seq.set_
  apply List.toFinset_card_of_nodup
  rw [List.nodup_iff_injective_get]
  intro i j hij
  by_contra hne
  have hne' : i.val ≠ j.val := fun e => hne (Fin.ext e)
  apply h i.val j.val ⟨i.isLt, j.isLt, hne'⟩
  rw [getElem!_pos xs i.val i.isLt, getElem!_pos xs j.val j.isLt]
  exact hij

theorem windowEntries_log :
    EphemeralLogImplementation.windowEntries 0 EphemeralLogAPI.logWindow =
      [0, 1, 2, 3] := by
  simp [EphemeralLogImplementation.windowEntries, EphemeralLogAPI.logWindow]

theorem contextEntries_non_message {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query) (ctx : EphemeralLogAPI.Context)
    (h : ∀ msg sigs, evt ≠ .message msg sigs) :
    let it := EphemeralLogImplementation.contextEntries codec evt q ctx
    theEntry ∈ it ∧ it.length = (JoinProgram.setOf_ it).card := by
  intro it
  have hit : it = (match ctx.interrupt () with
      | .wake num _ | .send num _ _ _ =>
        if num ≥ EphemeralLogAPI.logWindow then
          [num] ++ [0, 1, 2, 3] else [0, 1, 2, 3]
      | .noop => [0, 1, 2, 3]) := by
    simp only [it, EphemeralLogImplementation.contextEntries]
    cases evt with
    | message msg sigs => exact absurd rfl (h msg sigs)
    | _ => simp only [windowEntries_log]; rfl
  rw [hit]
  have hset : ∀ xs : List SeqNum, xs.Nodup →
      xs.length = (JoinProgram.setOf_ xs).card := fun xs hn =>
    (List.toFinset_card_of_nodup hn).symm
  cases ctx.interrupt () with
  | wake num _ =>
    dsimp only
    split_ifs with hn
    · refine ⟨by simp [theEntry], hset _ ?_⟩
      have : (4 : Nat) ≤ num := hn
      simp only [List.singleton_append, List.nodup_cons]
      refine ⟨fun hc => ?_, by decide⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      unfold SeqNum at *
      omega
    · exact ⟨by simp [theEntry], hset _ (by decide)⟩
  | send num _ _ _ =>
    dsimp only
    split_ifs with hn
    · refine ⟨by simp [theEntry], hset _ ?_⟩
      have : (4 : Nat) ≤ num := hn
      simp only [List.singleton_append, List.nodup_cons]
      refine ⟨fun hc => ?_, by decide⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      unfold SeqNum at *
      omega
    · exact ⟨by simp [theEntry], hset _ (by decide)⟩
  | noop => exact ⟨by simp [theEntry], hset _ (by decide)⟩

theorem baseTransitionAt_entry_zero {M : Type} (codec : Codec.Bytes (Message M))
    (dest : Nat) (c : JoinProgram.MapContext SeqNum
        EphemeralBroadcastAPI.Context)
    {Nonce : Type} (l : EnumeratedNetwork.LocalTransition Nonce)
    (hl : ∀ created src msg presigs, l ≠ .message created src msg presigs)
    (hc : theEntry ∈ c.iter ∧ c.iter.length =
        (JoinProgram.setOf_ c.iter).card) :
    JoinNetwork.baseTransitionAt codec (.local_ dest c l) theEntry =
      .local_ dest (c.kctx theEntry) l := by
  unfold JoinNetwork.baseTransitionAt
  cases l with
  | interrupt =>
    dsimp only
    simp [hc.2, hc.1]
  | timeout time => rfl
  | message created src msg presigs =>
     exact absurd rfl (hl created src msg presigs)

theorem entry_zero_interrupted_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ _ _ .interrupt => True
      | _ => False)
    (h2 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => False))
    (h3 : qy.isSome) :
    let trk := entryTr pcall0 cparams crypto codec st tr qy theEntry
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match tr.base, qy with
    | .local_ dest ctx _, some q =>
      let mctx := EphemeralLogImplementation.context codec evt q ctx
      trk.base = EnumeratedNetwork.Transition.local_ dest
          (mctx.kctx theEntry) .interrupt ∧
      (match trk.base with
        | .local_ _ kctx _ =>
          kctx.interrupt = EphemeralLogImplementation.interruptContext
              q ctx theEntry ∧
          kctx.unseal_ = ctx.unseal_ ∧
          kctx.checkTimedOut = ctx.checkTimedOut
        | .global _ => True)
    | _, _ => True := by
  intro trk evt
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h3
  subst hq
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · trivial
  · rw [htb] at h1 h2
    cases l with
    | interrupt =>
      dsimp only
      have hb := entryTr_base_local pcall0 cparams crypto codec st tr (some q)
        theEntry dest ctx .interrupt q htb h2 rfl
      have hevt : EnumeratedNetwork.transitionEvent crypto tr.base =
          .interrupt := by rw [htb]; rfl
      have hit := contextEntries_non_message codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx
        (by rw [hevt]; intro _ _ h; cases h)
      have hz := baseTransitionAt_entry_zero codec dest
        (EphemeralLogImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx)
        (Nonce := Nonce) .interrupt (by intro _ _ _ _ h; cases h) hit
      have htrk : trk.base = _ := hb.trans hz
      have hevt' : evt = EnumeratedNetwork.transitionEvent crypto tr.base := rfl
      rw [hevt']
      refine ⟨htrk, ?_⟩
      rw [htrk]
      exact ⟨rfl, rfl, rfl⟩
    | _ => exact h1.elim

theorem wrapTransition_local {M Context NN AS AN : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : Context)
    (st : ProofBuilder.AbstractState (Nat → Option AS) (Nat → Option AN))
    (dest : Nat) (c : Context) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ c', ProofBuilder.wrapTransition crypto codec ctx0 st (.local_ dest c l) =
      .local_ dest c' l := by
  unfold ProofBuilder.wrapTransition
  dsimp only
  split_ifs <;> cases l <;> exact ⟨_, rfl⟩

theorem entryTr_local_shape {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (kdest : Nat) (kctx : EphemeralBroadcastAPI.Context)
    (kl : EnumeratedNetwork.LocalTransition Nonce)
    (hk : (entryTr pcall0 cparams crypto codec st tr qy key).base =
        .local_ kdest kctx kl) :
    ∃ ctx l, tr.base = .local_ kdest ctx l ∧ (kl = l ∨ kl = .interrupt) ∧
      (∀ created src msg presigs, kl = .message created src msg presigs →
        l = .message created src msg presigs ∧
        match codec.dec msg with
        | some v => v.1 = key
        | none => False) := by
  rw [entryTr_base] at hk
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · rw [simRtr_global pcall0 cparams crypto codec st tr qy g htb] at hk
    simp [ProofBuilder.wrapTransition, JoinNetwork.baseTransitionAt] at hk
  · obtain ⟨c, hc, -⟩ :=
        simRtr_local pcall0 cparams crypto codec st tr qy dest ctx l htb
    rw [hc] at hk
    obtain ⟨c', hc'⟩ := wrapTransition_local crypto codec
      (ProofBuilder.treeOverNatContext0
          (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
          (Nonce := Nonce))) st dest c l
    rw [hc'] at hk
    have hb := baseTransitionAt_local codec dest c' l key
    rw [hk] at hb
    obtain ⟨hd, -, hl⟩ := hb
    subst hd
    refine ⟨ctx, l, rfl, hl, ?_⟩
    intro created src msg presigs hkl
    subst hkl
    unfold JoinNetwork.baseTransitionAt at hk
    cases l with
    | interrupt =>
      dsimp only at hk
      split_ifs at hk <;> simp at hk
    | timeout time => simp at hk
    | message created' src' msg' presigs' =>
      dsimp only at hk
      cases hdec : codec.dec msg' with
      | none =>
        rw [hdec] at hk
        dsimp only at hk
        split_ifs at hk <;> simp at hk
      | some kmsg =>
        rw [hdec] at hk
        dsimp only at hk
        split_ifs at hk with hkey
        · simp only [EnumeratedNetwork.Transition.local_.injEq,
              EnumeratedNetwork.LocalTransition.message.injEq] at hk
          obtain ⟨-, -, h1, h2, h3, h4⟩ := hk
          subst h1 h2 h3 h4
          refine ⟨rfl, ?_⟩
          rw [hdec]; exact hkey
        · simp at hk
        · simp at hk

theorem entry_step_shape_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (h : let trk := entryTr pcall0 cparams crypto codec st tr qy key
      match trk.base with
      | .local_ _ _ (.message _ _ _ _) => True
      | _ => False) :
    let trk := entryTr pcall0 cparams crypto codec st tr qy key
    match tr.base with
    | .local_ dest _ l =>
      match l with
      | .message created src msg presigs =>
        (match trk.base with
          | .local_ kdest _ kl =>
            kdest = dest ∧
            kl = .message created src msg presigs
          | .global _ => True) ∧
        EnumeratedNetwork.transitionEvent crypto trk.base =
            EnumeratedNetwork.transitionEvent crypto tr.base ∧
        (codec.dec msg).isSome ∧
        (match codec.dec msg with
          | some v => v.1 = key
          | none => False)
      | _ => False
    | .global _ => False := by
  intro trk
  simp only at h
  rcases hkb : trk.base with g | ⟨kdest, kctx, kl⟩
  · rw [hkb] at h; exact h.elim
  · rw [hkb] at h
    cases kl with
    | message created src msg presigs =>
      obtain ⟨ctx, l, htb, -, hm⟩ :=
        entryTr_local_shape pcall0 cparams crypto codec st tr qy key
        kdest kctx _ hkb
      obtain ⟨hl, hdec⟩ := hm created src msg presigs rfl
      subst hl
      rw [htb]
      dsimp only
      refine ⟨⟨rfl, rfl⟩, rfl, ?_, hdec⟩
      revert hdec
      cases codec.dec msg <;> simp
    | _ => exact h.elim

theorem entry_step_context_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (h2 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => False))
    (h3 : qy.isSome) :
    let trk := entryTr pcall0 cparams crypto codec st tr qy key
    match trk.base, tr.base with
    | .local_ _ kctx _, .local_ _ ctx _ =>
      kctx.unseal_ = ctx.unseal_ ∧
      kctx.checkTimedOut = ctx.checkTimedOut ∧
      ¬ kctx.retire ()
    | _, _ => True := by
  intro trk
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h3
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · cases trk.base <;> trivial
  · rw [htb] at h2
    rcases hkb : trk.base with g | ⟨kdest, kctx, kl⟩
    · trivial
    · obtain ⟨-, hkc, -⟩ :=
        entryTr_local_ctx pcall0 cparams crypto codec st tr qy key dest ctx l q
        htb h2 hq kdest kctx kl hkb
      subst hkc
      exact ⟨rfl, rfl, by
          simp
           [EphemeralLogImplementation.contextMap, RuntimeLibrary.futureFalse]⟩

theorem entry_step_intact_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st) (h2 : EntriesIntact st)
    (h3 : HonestQuery st tr qy) : Dafny.IMap.Mem st.extra key ∧
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome →
      Dafny.IMap.Mem st.nodes[id]!.get! key) ∧
    (let trk := entryTr pcall0 cparams crypto codec st tr qy key
     let stk := entrySt st key (h1.1 key)
     match trk.base with
     | .local_ kdest kctx _ =>
       kdest < stk.nodes.length ∧ stk.nodes[kdest]!.isSome
       →
       match tr.base with
       | .local_ dest _ _ =>
         kdest = dest ∧
         dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
         stk.nodes[kdest]! = some (st.nodes[dest]!.get! key).get! ∧
         qy.isSome ∧
         ¬ kctx.retire () ∧
         ¬ stk.nodes[kdest]!.get!.retired ∧
         ¬ AbstractEphemeralBroadcast.Retiring st.time trk ∧
         AbstractEphemeralBroadcast.RetireOk stk.nodes[kdest]!.get! trk
       | .global _ => False
     | .global _ => True) := by
  refine ⟨h1.1 key, fun id hid => h1.2.1 id key hid, ?_⟩
  intro trk stk
  rcases hkb : trk.base with g | ⟨kdest, kctx, kl⟩
  · trivial
  · dsimp only
    rintro ⟨hkl, hks⟩
    obtain ⟨ctx, l, htb, -, -⟩ :=
      entryTr_local_shape pcall0 cparams crypto codec st tr qy key
      kdest kctx kl hkb
    rw [htb]
    dsimp only
    obtain ⟨hdl, hds⟩ := nodesOverNat_some st.nodes key kdest hkl hks
    have hq : qy.isSome := by
      have := h3
      unfold HonestQuery at this
      rw [htb] at this
      exact this ⟨hdl, hds⟩
    obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.1 hq
    obtain ⟨-, hkc, -⟩ :=
      entryTr_local_ctx pcall0 cparams crypto codec st tr qy key kdest ctx l q
      htb ⟨hdl, hds⟩ hq' kdest kctx kl hkb
    have hr : ¬ kctx.retire () := by
      subst hkc; simp
          [EphemeralLogImplementation.contextMap, RuntimeLibrary.futureFalse]
    have hm := h1.2.1 kdest key ⟨hdl, hds⟩
    obtain ⟨-, hat⟩ := nodesOverNat_at_q st.nodes key kdest hdl hds hm
    have hat' : stk.nodes[kdest]! = some (st.nodes[kdest]!.get! key).get! := hat
    have hnr : ¬ stk.nodes[kdest]!.get!.retired := by
      rw [hat', Option.get!_some]; exact h2 kdest key ⟨hdl, hds, hm⟩
    have hi := eb_intact_step st.time stk.extra stk.nodes[kdest]!.get! trk
      (by rw [hkb]; exact hr) hnr
    exact ⟨rfl, hdl, hds, hat', hq, hr, hnr, hi⟩

theorem entryIntactStep_of {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st) (h2 : EntriesIntact st)
    (h3 : HonestQuery st tr qy) : ∀ e, st.extra key = some e → EntryIntactStep
      (⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat
        st.nodes key⟩ : AbstractEphemeralBroadcast.State P)
      (entryTr pcall0 cparams crypto codec st tr qy key) := by
  intro e he
  have hE : e = Dafny.IMap.get st.extra key (h1.1 key) := by
    have := Dafny.IMap.get_eq st.extra key (h1.1 key)
    rw [he] at this
    exact Option.some.inj this
  subst hE
  obtain ⟨-, -, hI⟩ :=
      entry_step_intact_aux pcall0 cparams crypto codec st tr qy key h1 h2 h3
  unfold EntryIntactStep
  revert hI
  dsimp only
  rcases (entryTr pcall0 cparams crypto codec st tr qy key).base with
    g | ⟨kdest, kctx, kl⟩
  · intro _; trivial
  · intro hI hd
    have hI' := hI hd
    revert hI'
    rcases tr.base with g | ⟨dest, ctx, l⟩
    · intro h; exact h.elim
    · rintro ⟨-, -, -, -, -, hr, hn, -⟩
      exact ⟨hr, hn⟩

theorem baseTransitionAt_message_zero {M : Type}
    (codec : Codec.Bytes (Message M))
    (dest : Nat) (q : Query) (ctx : EphemeralLogAPI.Context) {Nonce : Type}
    (created : Time) (src : NodeID) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce)) (sigs : List Signature) :
    let c := EphemeralLogImplementation.context codec (.message msg sigs) q ctx
    JoinNetwork.baseTransitionAt codec
      (.local_ dest c (.message created src msg presigs)) theEntry =
      if (match codec.dec
          msg with | some v => v.1 = theEntry | none => False) then
        .local_ dest (c.kctx theEntry) (.message created src msg presigs)
      else .global .noop := by
  intro c
  unfold JoinNetwork.baseTransitionAt
  dsimp only
  have hit : c.iter =
      (match codec.dec msg with | some v => [v.1, v.1 + 1] | none => []) := by
    simp only [c, EphemeralLogImplementation.context,
        EphemeralLogImplementation.contextEntries]
    cases codec.dec msg <;> rfl
  cases hd : codec.dec msg with
  | none =>
    rw [hd] at hit
    simp [hit]
  | some v =>
    rw [hd] at hit
    dsimp only
    by_cases hv : v.1 = theEntry
    · simp [hv]
    · simp only [hv, ↓reduceIte, hit]
      have hn : theEntry ∉ [v.1, v.1 + 1] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨fun e => hv e.symm, ?_⟩
        simp [theEntry]
      have h0 : theEntry ∉
          (if [v.1, v.1 + 1].length = (JoinProgram.setOf_ [v.1, v.1 + 1]).card
          then [v.1, v.1 + 1] else []) := by
        by_cases hlen :
            [v.1, v.1 + 1].length = (JoinProgram.setOf_ [v.1, v.1 + 1]).card
        · simp only [hlen, ↓reduceIte]; exact hn
        · simp only [hlen, ↓reduceIte]; simp
      simp only [h0, ↓reduceIte]

theorem entry_zero_stepped_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h2 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => False))
    (h3 : qy.isSome) :
    let trk := entryTr pcall0 cparams crypto codec st tr qy theEntry
    let apcall := interpretPrivateCall pcall0 codec
    (AbstractEphemeralLog.EntryStepped apcall
      (interpretExtra codec st) tr.base ↔
      match trk.base with
      | .local_ _ _ _ => True
      | .global _ => False) ∧
    (match trk.base, tr.base with
      | .local_ kdest kctx kl, .local_ dest ctx l =>
        kdest = dest ∧
        kctx.unseal_ = ctx.unseal_ ∧
        kctx.checkTimedOut = ctx.checkTimedOut ∧
        ((match kl with | .interrupt => True | _ => False) ↔
          (match l with | .interrupt => True | _ => False))
      | _, _ => True) ∧
    (match trk.base with
      | .local_ _ _ _ => True
      | .global g => g = .noop) := by
  intro trk apcall
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h3
  subst hq
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · rw [htb] at h2; exact h2.elim
  · rw [htb] at h2
    have hb := entryTr_base_local pcall0 cparams crypto codec st tr (some q)
      theEntry dest ctx l q htb h2 rfl
    have hentry : (interpretExtra codec st).params.entry = theEntry := by
      simp only [interpretExtra]; unfold interpretParams; split <;> rfl
    have htrk : trk.base = match (generalizing := false) l with
        | .interrupt => .local_ dest ((EphemeralLogImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).kctx
                         theEntry) .interrupt
        | .timeout time => .local_ dest
                            ((EphemeralLogImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).kctx theEntry)
                            (.timeout time)
        | .message created src msg presigs =>
          if (match codec.dec
              msg with | some v => v.1 = theEntry | none => False) then
            .local_ dest ((EphemeralLogImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).kctx theEntry)
              (.message created src msg presigs)
          else .global .noop := by
      rw [show trk.base = _ from hb]
      cases l with
      | interrupt =>
        have hevt : EnumeratedNetwork.transitionEvent crypto tr.base =
            .interrupt := by rw [htb]; rfl
        exact baseTransitionAt_entry_zero codec dest _
          (Nonce := Nonce) .interrupt (by intro _ _ _ _ h; cases h)
          (contextEntries_non_message codec _ q ctx
              (by rw [hevt]; intro _ _ h; cases h))
      | timeout time => rfl
      | message created src msg presigs =>
        have hevt : EnumeratedNetwork.transitionEvent crypto tr.base =
            .message msg (EnumeratedNetwork.signMessages crypto presigs src) := by
              rw [htb]; rfl
        rw [hevt]
        exact baseTransitionAt_message_zero codec dest q ctx created
            src msg presigs _
    have hctxk : ∀ kdest kctx kl, trk.base = .local_ kdest kctx kl →
        kctx.unseal_ = ctx.unseal_ ∧
          kctx.checkTimedOut = ctx.checkTimedOut := by
      intro kdest kctx kl hk
      obtain ⟨-, hkc, -⟩ :=
        entryTr_local_ctx pcall0 cparams crypto codec st tr (some q) theEntry
        dest ctx l q htb h2 rfl kdest kctx kl hk
      subst hkc; exact ⟨rfl, rfl⟩
    cases l with
    | interrupt =>
      dsimp only at htrk
      rw [htrk]
      refine ⟨by simp [AbstractEphemeralLog.EntryStepped], ?_, trivial⟩
      exact ⟨rfl, (hctxk _ _ _ htrk).1, (hctxk _ _ _ htrk).2, Iff.rfl⟩
    | timeout time =>
      dsimp only at htrk
      rw [htrk]
      refine ⟨by simp [AbstractEphemeralLog.EntryStepped], ?_, trivial⟩
      exact ⟨rfl, (hctxk _ _ _ htrk).1, (hctxk _ _ _ htrk).2, Iff.rfl⟩
    | message created src msg presigs =>
      have hst :
          AbstractEphemeralLog.EntryStepped apcall (interpretExtra codec st)
          (.local_ dest ctx (.message created src msg presigs)) ↔
          (match codec.dec
              msg with | some v => v.1 = theEntry | none => False) := by
        simp only [AbstractEphemeralLog.EntryStepped, hentry]
        simp only [apcall, interpretPrivateCall, interpretMsgEntry]
        cases codec.dec msg <;> simp
      rw [hst]
      dsimp only at htrk
      by_cases hc :
          (match codec.dec msg with | some v => v.1 = theEntry | none => False)
      · simp only [hc, ↓reduceIte] at htrk
        rw [htrk]
        refine ⟨by simp [hc], ?_, trivial⟩
        exact ⟨rfl, (hctxk _ _ _ htrk).1, (hctxk _ _ _ htrk).2, Iff.rfl⟩
      · simp only [hc, ↓reduceIte] at htrk
        rw [htrk]
        exact ⟨by simp [hc], trivial, rfl⟩

theorem proxy_extra {P Nonce : Type} (u : PreprepareAPI.UnsealQ)
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (st : AbstractEphemeralBroadcast.State P)
    (node : AbstractEphemeralBroadcast.Node) :
    (AbstractEphemeralBroadcast.proxy u pcall crypto st node).extra =
      st.extra := rfl

theorem proxy_time {P Nonce : Type} (u : PreprepareAPI.UnsealQ)
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (st : AbstractEphemeralBroadcast.State P)
    (node : AbstractEphemeralBroadcast.Node) :
    (AbstractEphemeralBroadcast.proxy u pcall crypto st node).time = st.time :=
      rfl

theorem eb_nextBase_send_new {P M Nonce : Type}
    (pcall0 : Codec.Bytes M → AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (hI : EntryIntactStep stk trk) (hs : stk.extra.send = none)
    (h : (AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto codec stk
        trk).send.isSome) :
    ∃ dest ctx l, trk.base = .local_ dest ctx l ∧ dest < stk.nodes.length ∧
      stk.nodes[dest]!.isSome ∧
      ((AbstractEphemeralBroadcast.HonestSendTransitionOk
          (AbstractEphemeralBroadcast.proxy ctx.unseal_
            (pcall0 codec) crypto stk stk.nodes[dest]!.get!) trk ∧
        ∃ val proof ocert, ctx.interrupt () = .send val proof ocert ∧
          (AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto codec
            stk trk).send = some (val, some proof)) ∨
       (¬ AbstractEphemeralBroadcast.HonestSendTransitionOk
          (AbstractEphemeralBroadcast.proxy ctx.unseal_
            (pcall0 codec) crypto stk stk.nodes[dest]!.get!) trk ∧
        AbstractEphemeralBroadcast.MaliciousSendTransitionOk
          (pcall0 codec) crypto (AbstractEphemeralBroadcast.proxy ctx.unseal_
            (pcall0 codec) crypto stk stk.nodes[dest]!.get!) trk ∧
        ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto trk.base =
          .message msg sigs ∧
          (AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto codec
            stk trk).send = some ((ctx.unseal_
              ((pcall0 codec).pproof ctx.unseal_ stk.extra.priv dest msg
              sigs).get! ()).get!.1, none))) := by
  revert h
  rw [AbstractEphemeralBroadcast.nextBase_old]
  rcases hb : trk.base with g | ⟨dest, ctx, l⟩
  · simp [hs]
  · dsimp only
    split
    · simp [hs]
    next hd =>
      have hd' : dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome :=
          not_not.1 hd
      obtain ⟨-, -, hr, -⟩ := entryIntactStep_local stk trk hI dest ctx l hb hd'
      unfold AbstractEphemeralBroadcast.nextExtra
      simp only [hb, proxy_extra, proxy_time, hr, decide_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      intro h
      refine ⟨dest, ctx, l, rfl, hd'.1, hd'.2, ?_⟩
      revert h
      unfold AbstractEphemeralBroadcast.nextSend
      simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      intro h
      by_cases H : AbstractEphemeralBroadcast.HonestSendTransitionOk
          (AbstractEphemeralBroadcast.proxy ctx.unseal_
            (pcall0 codec) crypto stk stk.nodes[dest]!.get!) trk
      · have hint := H
        simp only [AbstractEphemeralBroadcast.HonestSendTransitionOk, hb]
            at hint
        obtain ⟨-, -, -, -, hsnd⟩ := hint
        simp only [H, ↓reduceIte] at h ⊢
        left
        revert h hsnd
        cases ctx.interrupt () with
        | send val proof ocert =>
           intro _ _; exact ⟨trivial, val, proof, ocert, rfl, by simp⟩
        | _ => intro a _; exact a.elim
      · simp only [H, ↓reduceIte] at h ⊢
        right
        by_cases Mal : AbstractEphemeralBroadcast.MaliciousSendTransitionOk
            (pcall0 codec) crypto
            (AbstractEphemeralBroadcast.proxy ctx.unseal_
              (pcall0 codec) crypto stk stk.nodes[dest]!.get!) trk
        · simp only [Mal, ↓reduceIte] at h ⊢
          refine ⟨not_false, trivial, ?_⟩
          revert h
          rw [← hb]
          cases EnumeratedNetwork.transitionEvent crypto trk.base with
          | message msg sigs => intro _; exact ⟨msg, sigs, rfl, by simp⟩
          | _ => simp
        · exfalso
          revert h
          simp only [Mal, ↓reduceIte, Option.isSome_none,
              Bool.false_eq_true, imp_false]
          exact not_false

theorem simNext_extra_key_tr {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let trk := entryTr pcall0 cparams crypto codec st tr qy key
    match st.extra key, st'.extra key with
      | some e, some e' =>
        e' = e ∨
        ((match trk.base with | .global .noop => False | _ => True) ∧
         e' = AbstractEphemeralBroadcast.nextBase
              (pcall0 (JoinProgram.codecAt codec key)) crypto
              (JoinProgram.codecAt codec key)
              ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat
                  st.nodes key⟩ trk)
      | _, _ => True := by
  intro st' trk
  have hshape :=
    (next_shape   (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto codec pcall0)
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
    st (simRtr pcall0 cparams crypto codec st tr qy)).1
  rcases hshape with hx | hx
  · have hx' : st'.extra = st.extra := hx
    rw [hx']
    cases st.extra key <;> simp
  · have hx' : st'.extra =
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
            codec pcall0) st
        (simRtr pcall0 cparams crypto codec st tr qy) := hx
    rw [hx']
    have hk := (sim_extra_key pcall0 cparams crypto codec st
      (simRtr pcall0 cparams crypto codec st tr qy) key).2
    revert hk
    cases st.extra key with
    | none => intro _; trivial
    | some e =>
      cases ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
        codec pcall0) st (simRtr pcall0 cparams crypto codec st tr qy) key with
      | none => intro _; trivial
      | some e' =>
        dsimp only
        split
        · intro h; exact Or.inl h
        next x hne =>
          intro h
          refine Or.inr ⟨?_, h⟩
          have hT : trk.base = (JoinNetwork.transitionAt codec
              { base := ProofBuilder.wrapTransition crypto codec
                  (ProofBuilder.treeOverNatContext0
                      (AbstractEphemeralBroadcast.spec (Private := P)
                      (Message := M) (Nonce := Nonce))) st
                      (simRtr pcall0 cparams crypto codec st tr qy).base,
                abs := (simRtr pcall0 cparams crypto codec st tr qy).abs }
                  key).base := rfl
          rw [hT]
          revert hne
          cases (JoinNetwork.transitionAt codec
              { base := ProofBuilder.wrapTransition crypto codec
                  (ProofBuilder.treeOverNatContext0
                      (AbstractEphemeralBroadcast.spec (Private := P)
                      (Message := M) (Nonce := Nonce))) st
                      (simRtr pcall0 cparams crypto codec st tr qy).base,
                abs := (simRtr pcall0 cparams crypto codec st tr qy).abs }
                  key).base with
          | global g => cases g <;> simp
          | local_ _ _ _ => simp

theorem step_extra_key_base {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (Dafny.IMap.Mem st'.extra key ↔ Dafny.IMap.Mem st.extra key) ∧
    (match st.extra key, st'.extra key with
      | some e, some e' => e'.params = e.params
      | _, _ => True) ∧
    (match st.extra key, st'.extra key with
      | some e, some e' =>
        AbstractEphemeralBroadcast.CheckCertificateMonotonic
          (pcall0 (JoinProgram.codecAt codec key)).certx e.priv e'.priv
      | _, _ => True) := by
  intro st'
  have hm := (simNext_extra_key pcall0 cparams crypto codec st tr qy key).1
  have hk := simNext_extra_key_tr pcall0 cparams crypto codec st tr qy key
  refine ⟨hm, ?_⟩
  dsimp only at hk
  revert hk
  cases st.extra key with
  | none => intro _; exact ⟨trivial, trivial⟩
  | some e =>
    cases st'.extra key with
    | none => intro _; exact ⟨trivial, trivial⟩
    | some e' =>
      rintro (h | ⟨-, h⟩)
      · subst h
        exact ⟨rfl, checkCertificateMonotonic_refl _ _⟩
      · subst h
        have := eb_nextBase_facts pcall0 crypto (JoinProgram.codecAt codec key)
          ⟨st.stable, st.delay, st.time, e,
              ProofBuilder.nodesOverNat st.nodes key⟩
          (entryTr pcall0 cparams crypto codec st tr qy key)
        exact ⟨this.1, this.2.2⟩

theorem step_extra_key_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (h1 : InvarAt st) (h2 : EntriesIntact st)
    (h3 : HonestQuery st tr qy) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (Dafny.IMap.Mem st'.extra key ↔ Dafny.IMap.Mem st.extra key) ∧
    (match st.extra key, st'.extra key with
      | some e, some e' => e'.params = e.params
      | _, _ => True) ∧
    (match st.extra key, st'.extra key with
      | some e, some e' => e.send.isSome → e'.send = e.send
      | _, _ => True) ∧
    (match st.extra key, st'.extra key with
      | some e, some e' =>
        AbstractEphemeralBroadcast.CheckCertificateMonotonic
          (pcall0 (JoinProgram.codecAt codec key)).certx e.priv e'.priv
      | _, _ => True) := by
  intro st'
  have hm := (simNext_extra_key pcall0 cparams crypto codec st tr qy key).1
  have hk := simNext_extra_key_tr pcall0 cparams crypto codec st tr qy key
  refine ⟨hm, ?_⟩
  dsimp only at hk
  have hI :=
      entryIntactStep_of pcall0 cparams crypto codec st tr qy key h1 h2 h3
  revert hk hI
  cases st.extra key with
  | none => intro _ _; exact ⟨trivial, trivial, trivial⟩
  | some e =>
    cases st'.extra key with
    | none => intro _ _; exact ⟨trivial, trivial, trivial⟩
    | some e' =>
      rintro (h | ⟨-, h⟩) hI
      · subst h
        exact ⟨rfl, fun _ => rfl, checkCertificateMonotonic_refl _ _⟩
      · subst h
        have := eb_nextBase_facts pcall0 crypto (JoinProgram.codecAt codec key)
          ⟨st.stable, st.delay, st.time, e,
              ProofBuilder.nodesOverNat st.nodes key⟩
          (entryTr pcall0 cparams crypto codec st tr qy key)
        exact ⟨this.1, this.2.1 (hI e rfl), this.2.2⟩

theorem eb_nextBase_global_send {P M Nonce : Type}
    (pcall0 : Codec.Bytes M → AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hb : trk.base = .global g) :
    (AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto codec stk
        trk).send = stk.extra.send := by
  rw [AbstractEphemeralBroadcast.nextBase_old]
  rw [hb]

theorem entryValues_step_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (p : ViewValue × ViewProof)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True))
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (EntryValueAt st.extra p → EntryValueAt st'.extra p) ∧
    (match tr.base with
      | .local_ _ _ _ => True
      | .global _ => EntryValueAt st'.extra p → EntryValueAt st.extra p) ∧
    (match tr.base with
      | .local_ _ ctx _ =>
        AbstractEphemeralLog.ValidContextInterrupt ctx ∧
        EntryValueAt st'.extra p ∧ ¬ EntryValueAt st.extra p
        → AbstractEphemeralLog.ValidContextValueAt p ctx.unseal_
      | .global _ => True) := by
  intro st'
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    obtain ⟨hm, -, hs, -⟩ :=
        step_extra_key_aux pcall0 cparams crypto codec st tr qy k hinv hint hhq
    revert hk hs hm
    cases hek : st.extra k with
    | none => intro hk; exact hk.elim
    | some e =>
      intro hk hm hs
      have hm' : Dafny.IMap.Mem st'.extra k :=
          hm.2 (by simp [Dafny.IMap.Mem, hek])
      revert hs
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hm'
      simp only [st'] at he'
      rw [he']
      intro hs
      simp only
      rw [hs hk.1]
      exact hk
  · rcases htb : tr.base with g | ⟨dest, ctx, l⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hx := simNext_extra_key_tr pcall0 cparams crypto codec st tr qy k
      obtain ⟨hm, -⟩ :=
          step_extra_key_base pcall0 cparams crypto codec st tr qy k
      revert hk hx hm
      simp only [st']
      cases st'e : (simNext pcall0 cparams crypto codec st tr qy).extra k with
      | none => intro hk; exact hk.elim
      | some e' =>
        cases ste : st.extra k with
        | none => intro _ _ hm; simp [Dafny.IMap.Mem, st'e, ste] at hm
        | some e =>
          intro hk hx _
          dsimp only at hx hk ⊢
          rcases hx with hx | ⟨-, hx⟩
          · rw [← hx]; exact hk
          · rw [hx, eb_nextBase_global_send _ _ _ _ _ g
              (entryTr_base_global pcall0 cparams crypto codec st tr qy
                  k g htb)] at hk
            exact hk
    · trivial
  · rcases htb : tr.base with g | ⟨dest, ctx, l⟩
    · trivial
    · rw [htb] at h1 h2
      rintro ⟨hvi, ⟨k, hk⟩, hn⟩
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h2
      have hx := simNext_extra_key_tr pcall0 cparams crypto codec st tr qy k
      obtain ⟨hm, -, hsk, -⟩ :=
          step_extra_key_aux pcall0 cparams crypto codec st tr qy
          k hinv hint hhq
      revert hk hx hm hsk
      simp only [st']
      cases st'e : (simNext pcall0 cparams crypto codec st tr qy).extra k with
      | none => intro hk; exact hk.elim
      | some e' =>
        cases ste : st.extra k with
        | none => intro _ _ hm; simp [Dafny.IMap.Mem, st'e, ste] at hm
        | some e =>
          intro hk hx _ hsk
          dsimp only at hx hk hsk
          obtain ⟨hs1, hs2, hv1, hv2⟩ := hk
          have hsn : e.send = none := by
            cases hes : e.send with
            | none => rfl
            | some sd =>
              exfalso; apply hn
              refine ⟨k, ?_⟩
              simp only [ste]
              have := hsk (by simp [hes])
              rw [← this]
              exact ⟨hs1, hs2, hv1, hv2⟩
          rcases hx with hx | ⟨-, hx⟩
          · rw [hx, hsn] at hs1; simp at hs1
          · obtain ⟨kdest, kctx, kl, hkb, -, -, hor⟩ :=
              eb_nextBase_send_new pcall0 crypto _ _ _
              (entryIntactStep_of pcall0 cparams crypto codec st tr qy k hinv
                  hint hhq e ste) hsn
              (by rw [← hx]; exact hs1)
            rcases hor with ⟨-, val, proof, ocert, hint, hsend⟩
                             | ⟨-, -, msg, sigs, -, hsend⟩
            · rw [← hx] at hsend
              have hei :=
                entry_step_interrupt_aux pcall0 cparams crypto codec st tr qy k
                (by rw [htb]; exact h1) h2
              simp only [htb, hkb, hint] at hei
              have hei1 := hei.1
              have hvc := hvi.2
              revert hvc hei1
              cases ctx.interrupt () with
              | send num val' proof' ocert' =>
                intro hei1 hvc
                obtain ⟨-, hpf, hval, hoc⟩ := hei1
                simp only at hvc
                subst hpf hval hoc
                rw [hsend] at hv1 hv2
                simp only [Option.get!_some] at hv1 hv2
                obtain ⟨p1, p2⟩ := p
                simp only at hv1 hv2
                subst hv1 hv2
                simp [AbstractEphemeralLog.ValidContextValueAt, hvc]
              | _ => intro h _; exact h.elim
            · rw [hx, hsend] at hs2; simp at hs2

theorem simNext_nodes {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    (∀ id : Nat, id < st.nodes.length →
      st'.nodes[id]!.isSome = st.nodes[id]!.isSome ∧
      (st.nodes[id]!.isSome → st'.nodes[id]!.get! = st.nodes[id]!.get! ∨
        ((match tr.base with | .local_ _ _ _ => True | .global _ => False) ∧
         st'.nodes[id]!.get! =
           ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
               codec pcall0) st
           (simRtr pcall0 cparams crypto codec st tr qy) id
             st.nodes[id]!.get!))) := by
  intro st'
  have hshape :=
    (next_shape   (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto codec pcall0)
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
    st (simRtr pcall0 cparams crypto codec st tr qy)).2
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · rw [simRtr_global pcall0 cparams crypto codec st tr qy g htb] at hshape
    have hn : st'.nodes = st.nodes := hshape
    rw [hn]
    exact ⟨rfl, fun id _ => ⟨rfl, fun _ => Or.inl rfl⟩⟩
  · obtain ⟨c, hc, -⟩ :=
        simRtr_local pcall0 cparams crypto codec st tr qy dest ctx l htb
    rw [hc] at hshape
    have hn : st'.nodes = ProofBuilder.nextNodes
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
            codec pcall0) st
        (simRtr pcall0 cparams crypto codec st tr qy) := hshape.2
    rw [hn]
    refine ⟨ProofBuilder.nextNodes_spec _ _ _, fun id hid => ?_⟩
    have hl : id < (ProofBuilder.nextNodes
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
            codec pcall0) st
        (simRtr pcall0 cparams crypto codec st tr qy)).length := by
      rw [ProofBuilder.nextNodes_spec]; exact hid
    rw [getElem!_pos _ id hl, getElem!_pos st.nodes id hid]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.gen, Fin.getElem_fin,
        List.getElem_ofFn]
    cases st.nodes[id] with
    | none => simp
    | some n =>
      simp only [Option.isSome_some, Option.get!_some, true_and, forall_const]
      exact Or.inr trivial

theorem sim_node_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum) :
    let node1 :=
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
        st
      (simRtr pcall0 cparams crypto codec st tr qy) id node
    let trk := entryTr pcall0 cparams crypto codec st tr qy key
    (Dafny.IMap.Mem node1 key ↔ Dafny.IMap.Mem st.extra key ∧
        Dafny.IMap.Mem node key) ∧
    (match st.extra key, node key, node1 key with
      | some e, some n, some n' =>
        (match trk.base with
          | .global .noop => n' = n
          | _ => n' = AbstractEphemeralBroadcast.nextNode
              (pcall0 (JoinProgram.codecAt codec key)) crypto
              (JoinProgram.codecAt codec key)
              ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat
                  st.nodes key⟩ trk id n)
      | _, _, _ => True) := by
  intro node1 trk
  have hdef : node1 key =
      if h : Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem node key then
        some
          (ProofBuilder.treeOverNatVertexNodeKey
            (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
            (Nonce := Nonce)) crypto codec pcall0 st
            (simRtr pcall0 cparams crypto codec st tr qy) id
          (Dafny.IMap.get st.extra key h.1) (Dafny.IMap.get node key h.2) key)
      else none := rfl
  constructor
  · rw [Dafny.IMap.Mem, hdef]
    by_cases h : Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem node key
    · simp only [h, dite_true, Option.isSome_some, and_self]
    · simp only [h, dite_false, Option.isSome_none, Bool.false_eq_true]
  · cases he : st.extra key with
    | none => trivial
    | some e =>
      cases hn : node key with
      | none => trivial
      | some n =>
        have hm : Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem node key := by
          simp [Dafny.IMap.Mem, he, hn]
        have hg1 : Dafny.IMap.get st.extra key hm.1 = e := by
          have := Dafny.IMap.get_eq _ _ hm.1; rw [he] at this
          exact (Option.some.inj this).symm
        have hg2 : Dafny.IMap.get node key hm.2 = n := by
          have := Dafny.IMap.get_eq _ _ hm.2; rw [hn] at this
          exact (Option.some.inj this).symm
        rw [hdef]
        simp only [hm, and_self, dite_true, hg1, hg2]
        unfold ProofBuilder.treeOverNatVertexNodeKey
        simp only [trk, entryTr, simRtr, ProofBuilder.treeOverNatContext0]
        split
        next heq => simp only [heq]
        next x hne =>
          split
          next heq2 => exfalso; exact hne heq2
          · rfl

theorem eb_nextNodeViewProof_facts {P M Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractEphemeralBroadcast.StateProxy P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce) :
    let v := AbstractEphemeralBroadcast.nextNodeViewProof pcall
      crypto codec sp trk
    (sp.node.vproof.isSome → v = sp.node.vproof) ∧
    (v.isSome ∧ sp.node.vproof.isNone →
      ∃ dest ctx l, trk.base = .local_ dest ctx l ∧
        (((ctx.unseal_ v.get!.1 ()).isSome ∧
          v = some (v.get!.1, (ctx.unseal_ v.get!.1 ()).get!.1,
              (ctx.unseal_ v.get!.1 ()).get!.2)) ∨
         ((∃ val proof ocert, ctx.interrupt () = .send val proof ocert ∧
            v = some (proof, val, ocert)) ∨
          (∃ proof, ctx.interrupt () = .wake proof ∧
            ((ctx.unseal_ proof ()).isSome →
              v = some (proof, (ctx.unseal_ proof ()).get!.1,
                  (ctx.unseal_ proof ()).get!.2)) ∧
            ((ctx.unseal_ proof ()).isNone →
                v = some (proof, none, none)))))) := by
  intro v
  simp only [v]
  unfold AbstractEphemeralBroadcast.nextNodeViewProof
  rcases hb : trk.base with g | ⟨dest, ctx, l⟩
  · exact ⟨fun _ => rfl, fun ⟨h1, h2⟩ => by
      rw [Option.isNone_iff_eq_none] at h2; rw [h2] at h1; simp at h1⟩
  · dsimp only
    generalize hev :
        EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l) =
        evt
    cases evt with
    | message msg sigs =>
      simp only [↓reduceIte]
      unfold AbstractEphemeralBroadcast.nextMessageViewProof
      dsimp only
      by_cases hc0 : (codec.dec msg).isSome = true ∧
          sp.node.vproof.isNone = true
      · simp only [hc0, and_self, ↓reduceIte]
        refine ⟨fun hs => ?_, fun ⟨h1, _⟩ => ⟨dest, ctx, l, rfl, Or.inl ?_⟩⟩
        · have := hc0.2; rw [Option.isNone_iff_eq_none]
              at this; rw [this] at hs; simp at hs
        · split_ifs at h1 ⊢ with hc1 hc2
          · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hc1.2
            simp [hu]
          · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hc2.2.1
            simp [hu]
          · have := hc0.2; rw [Option.isNone_iff_eq_none]
                at this; rw [this] at h1; simp at h1
      · simp only [hc0, ↓reduceIte]
        refine ⟨fun _ => trivial, fun ⟨h1, h2⟩ => ?_⟩
        rw [Option.isNone_iff_eq_none] at h2; rw [h2] at h1; simp at h1
    | _ =>
      simp only [↓reduceIte]
      by_cases hw : AbstractEphemeralBroadcast.InterruptWakeTransitionOk
          sp.size sp.node trk
      · simp only [hw, ↓reduceIte]
        have hw' := hw
        simp only [AbstractEphemeralBroadcast.InterruptWakeTransitionOk, hb]
            at hw'
        obtain ⟨-, -, hnv, hsw⟩ := hw'
        refine ⟨fun hs => ?_, fun _ => ⟨dest, ctx, l, rfl, Or.inr ?_⟩⟩
        · rw [Option.isNone_iff_eq_none] at hnv; rw [hnv] at hs; simp at hs
        · revert hsw
          cases ctx.interrupt () with
          | send val proof ocert =>
             intro _; exact Or.inl ⟨val, proof, ocert, rfl, rfl⟩
          | wake proof =>
            intro _
            refine Or.inr ⟨proof, rfl, fun hu => ?_, fun hu => ?_⟩
            · simp [hu]
            · simp only [Option.isNone_iff_eq_none] at hu; simp [hu]
          | noop => intro h; simp at h
      · simp only [hw, ↓reduceIte]
        refine ⟨fun _ => trivial, fun ⟨h1, h2⟩ => ?_⟩
        rw [Option.isNone_iff_eq_none] at h2; rw [h2] at h1; simp at h1

theorem eb_nextNodeRule_fields {P M Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractEphemeralBroadcast.StateProxy P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (hR : ¬ AbstractEphemeralBroadcast.Retiring sp.time trk) :
    let r := AbstractEphemeralBroadcast.nextNodeRule pcall crypto codec sp trk
    r.vproof = AbstractEphemeralBroadcast.nextNodeViewProof pcall
      crypto codec sp trk ∧
    (sp.node.precv.isSome → r.precv = sp.node.precv) ∧
    (r.precv = sp.node.precv ∨ (trk.abs.precv.isSome ∧ r.precv = trk.abs.precv ∧
        ∃ dest ctx l, trk.base = .local_ dest ctx l ∧
          (ctx.unseal_ trk.abs.precv.get!.2 ()).isSome ∧
          (ctx.unseal_ trk.abs.precv.get!.2 ()).get!.1 =
            trk.abs.precv.get!.1)) ∧
    (r.pcert = sp.node.pcert ∨
      ∃ pcrt pval, r.pcert = some (pcrt, pval) ∧
        pcall.certx sp.extra.priv pcrt = some pval) := by
  intro r
  have hpre : ∀ x : Option (ViewValue × ViewProof),
      x = (if sp.node.precv.isSome then sp.node.precv
           else if trk.abs.precv.isSome ∧
              (match trk.base with
                | .local_ _ ctx _ =>
                  (ctx.unseal_ trk.abs.precv.get!.2 ()).isSome ∧
                  (ctx.unseal_ trk.abs.precv.get!.2 ()).get!.1 =
                      trk.abs.precv.get!.1
                | .global _ => False)
             then trk.abs.precv else sp.node.precv) →
      (sp.node.precv.isSome → x = sp.node.precv) ∧
      (x = sp.node.precv ∨
        (trk.abs.precv.isSome ∧ x = trk.abs.precv ∧
          ∃ dest ctx l, trk.base = .local_ dest ctx l ∧
            (ctx.unseal_ trk.abs.precv.get!.2 ()).isSome ∧
            (ctx.unseal_ trk.abs.precv.get!.2 ()).get!.1 =
              trk.abs.precv.get!.1)) := by
    intro x hx
    subst hx
    by_cases h1 : sp.node.precv.isSome
    · simp only [h1, ↓reduceIte, true_or, and_self, forall_const]
    · simp only [h1, ↓reduceIte, Bool.false_eq_true, false_implies, true_and]
      split_ifs with h2
      · right
        refine ⟨h2.1, rfl, ?_⟩
        obtain ⟨h2a, h2b⟩ := h2
        revert h2b
        cases trk.base with
        | local_ dest ctx l => intro h2b; exact ⟨dest, ctx, l, rfl, h2b⟩
        | global g => intro h; exact h.elim
      · left; rfl
  simp only [r]
  generalize hr :
      AbstractEphemeralBroadcast.nextNodeRule pcall crypto codec sp trk = res
  unfold AbstractEphemeralBroadcast.nextNodeRule at hr
  dsimp only at hr
  simp only [hR, ↓reduceIte] at hr
  generalize hpv : (if sp.node.precv.isSome then sp.node.precv
           else if trk.abs.precv.isSome ∧
              (match trk.base with
                | .local_ _ ctx _ =>
                  (ctx.unseal_ trk.abs.precv.get!.2 ()).isSome ∧
                  (ctx.unseal_ trk.abs.precv.get!.2 ()).get!.1 =
                      trk.abs.precv.get!.1
                | .global _ => False)
             then trk.abs.precv else sp.node.precv) = pv at hr
  have hpv' := hpre pv hpv.symm
  repeat' split at hr
  all_goals (subst hr; refine ⟨rfl, hpv'.1, hpv'.2, ?_⟩)
  all_goals first
    | exact Or.inl rfl
    | (right; exact ⟨_, _, rfl, by assumption⟩)

theorem eb_nextNodeLocal_fields {P M Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractEphemeralBroadcast.StateProxy P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (hR : ¬ AbstractEphemeralBroadcast.Retiring sp.time trk) :
    let r := AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp trk
    r.vproof = AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto
        codec sp trk ∧
    (sp.node.precv.isSome → r.precv = sp.node.precv) ∧
    (r.precv = sp.node.precv ∨ (trk.abs.precv.isSome ∧ r.precv = trk.abs.precv ∧
        ∃ dest ctx l, trk.base = .local_ dest ctx l ∧
          (ctx.unseal_ trk.abs.precv.get!.2 ()).isSome ∧
          (ctx.unseal_ trk.abs.precv.get!.2 ()).get!.1 =
            trk.abs.precv.get!.1)) ∧
    (r.pcert = sp.node.pcert ∨
      ∃ pcrt pval, r.pcert = some (pcrt, pval) ∧
        pcall.certx sp.extra.priv pcrt = some pval) :=
  eb_nextNodeRule_fields pcall crypto codec sp trk hR

theorem sim_node_key_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum)
    (e : AbstractEphemeralBroadcast.ExtraState P) (he : st.extra key = some e)
    (hm : Dafny.IMap.Mem node key) :
    let node1 :=
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
        st
      (simRtr pcall0 cparams crypto codec st tr qy) id node
    let trk := entryTr pcall0 cparams crypto codec st tr qy key
    let codeck := JoinProgram.codecAt codec key
    let stk : AbstractEphemeralBroadcast.State P :=
      ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat st.nodes key⟩
    Dafny.IMap.Mem node1 key ∧
    ((node1 key).get! = (node key).get! ∨
     ∃ ctx l, trk.base = .local_ id ctx l ∧
       (node1 key).get! = AbstractEphemeralBroadcast.nextNodeLocal
         (pcall0 codeck) crypto codeck
         (AbstractEphemeralBroadcast.proxy ctx.unseal_ (pcall0 codeck) crypto
             stk (node key).get!)
         trk) := by
  intro node1 trk codeck stk
  obtain ⟨hmem, hk⟩ :=
      sim_node_key pcall0 cparams crypto codec st tr qy id node key
  have hm1 : Dafny.IMap.Mem node1 key :=
      hmem.2 ⟨by simp [Dafny.IMap.Mem, he], hm⟩
  refine ⟨hm1, ?_⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.1 hm1
  revert hk
  simp only [node1] at hn' ⊢
  rw [he, hn, hn']
  simp only [Option.get!_some]
  rcases hb : (entryTr pcall0 cparams crypto codec st tr qy key).base with
    g | ⟨kdest, kctx, kl⟩
  · cases g
    · intro h
      left
      simp only [AbstractEphemeralBroadcast.nextNode, hb] at h
      exact h
    · intro h
      left
      simp only [AbstractEphemeralBroadcast.nextNode, hb] at h
      exact h
    · intro h; left; exact h
  · intro h
    simp only [AbstractEphemeralBroadcast.nextNode, hb] at h
    by_cases hid : id = kdest
    · subst hid
      simp only [↓reduceIte] at h
      right
      exact ⟨kctx, kl, rfl, h⟩
    · simp only [hid, ↓reduceIte] at h
      left; exact h

theorem sim_node_key_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum)
    (e : AbstractEphemeralBroadcast.ExtraState P) (he : st.extra key = some e)
    (hm : Dafny.IMap.Mem node key) :
    let node1 :=
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
        st
      (simRtr pcall0 cparams crypto codec st tr qy) id node
    (node1 key).get! = AbstractEphemeralBroadcast.nextNode
      (pcall0 (JoinProgram.codecAt codec key)) crypto
      (JoinProgram.codecAt codec key)
      ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat st.nodes key⟩
      (entryTr pcall0 cparams crypto codec st tr qy key) id
        (node key).get! := by
  intro node1
  obtain ⟨hmem, hk⟩ :=
      sim_node_key pcall0 cparams crypto codec st tr qy id node key
  have hm1 : Dafny.IMap.Mem node1 key :=
      hmem.2 ⟨by simp [Dafny.IMap.Mem, he], hm⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.1 hm1
  revert hk
  simp only [node1] at hn' ⊢
  rw [he, hn, hn']
  simp only [Option.get!_some]
  rcases hb : (entryTr pcall0 cparams crypto codec st tr qy key).base with
    g | ⟨kdest, kctx, kl⟩
  · cases g <;> intro h <;> simp only [AbstractEphemeralBroadcast.nextNode, hb] at h ⊢ <;>
      exact h
  · intro h; exact h

theorem nodeAt_some {P : Type} (st : State P) (id : NodeID)
    (h : id < st.nodes.length ∧ st.nodes[id]!.isSome) :
    id < st.nodes.length ∧ st.nodes[id]! = some st.nodes[id]!.get! := by
  refine ⟨h.1, ?_⟩
  have := h.2
  revert this
  cases st.nodes[id]! <;> simp

theorem sim_node_key_intact {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum)
    (h1 : InvarAt st) (h2 : EntriesIntact st) (h3 : HonestQuery st tr qy)
    (hnode : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (e : AbstractEphemeralBroadcast.ExtraState P) (he : st.extra key = some e)
    (kctx : EphemeralBroadcastAPI.Context) (kl : EnumeratedNetwork.LocalTransition Nonce)
    (hkb : (entryTr pcall0 cparams crypto codec st tr qy key).base =
        .local_ id kctx kl) :
    let trk := entryTr pcall0 cparams crypto codec st tr qy key
    let stk : AbstractEphemeralBroadcast.State P :=
      ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat st.nodes key⟩
    let sp := AbstractEphemeralBroadcast.proxy kctx.unseal_
      (pcall0 (JoinProgram.codecAt codec key)) crypto stk (node key).get!
    ¬ kctx.retire () ∧ ¬ (node key).get!.retired ∧
    ¬ AbstractEphemeralBroadcast.Retiring sp.time trk ∧
    AbstractEphemeralBroadcast.RetireOk sp.node trk := by
  intro trk stk sp
  have hs : st.nodes[id]!.isSome := by rw [hnode.2]; rfl
  have hn : st.nodes[id]!.get! = node := by rw [hnode.2]; rfl
  have hm := h1.2.1 id key ⟨hnode.1, hs⟩
  obtain ⟨hl, hat⟩ := nodesOverNat_at_q st.nodes key id hnode.1 hs hm
  rw [hn] at hat
  have hI :=
      entryIntactStep_of pcall0 cparams crypto codec st tr qy key h1 h2 h3 e he
  obtain ⟨hr, hnr, hret, hok⟩ := entryIntactStep_local stk trk hI id kctx kl hkb
    ⟨hl, by show (ProofBuilder.nodesOverNat st.nodes key)[id]!.isSome; rw [hat];
             rfl⟩
  have hat' : stk.nodes[id]!.get! = (node key).get! := by
    show (ProofBuilder.nodesOverNat st.nodes key)[id]!.get! = _
    rw [hat]; rfl
  rw [hat'] at hnr hok
  exact ⟨hr, hnr, hret, hok⟩

theorem sim_node_key_not_retiring {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (id : NodeID)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h4 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True))
    (kctx : EphemeralBroadcastAPI.Context) (kl : EnumeratedNetwork.LocalTransition Nonce)
    (hkb : (entryTr pcall0 cparams crypto codec st tr qy key).base =
        .local_ id kctx kl)
    (time : Time) :
    ¬ kctx.retire () ∧
    ¬ AbstractEphemeralBroadcast.Retiring time
        (entryTr pcall0 cparams crypto codec st tr qy key) := by
  obtain ⟨ctx, l, htb, -, -⟩ :=
    entryTr_local_shape pcall0 cparams crypto codec st tr qy key id kctx kl hkb
  have hc := entry_step_context_aux pcall0 cparams crypto codec st tr qy key
    (by rw [htb]; exact h3) (by rw [htb] at h4; exact h4)
  dsimp only at hc
  rw [hkb, htb] at hc
  refine ⟨hc.2.2, ?_⟩
  unfold AbstractEphemeralBroadcast.Retiring
  rw [hkb]
  exact fun h => hc.2.2 h.1

theorem stepNode_prepare_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (hnode : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (h1 : EntriesInState st.extra) (h2 : Dafny.IMap.Mem node key) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
        st rtr id
      node
    Dafny.IMap.Mem node1 key ∧
    ((node key).get!.pcert.isSome → (node1 key).get!.pcert.isSome) := by
  intro rtr node1
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1 key)
  obtain ⟨hm, hor⟩ :=
      sim_node_key_step pcall0 cparams crypto codec st tr qy id node key e he h2
  refine ⟨hm, fun hp => ?_⟩
  rcases hor with h | ⟨ctx, l, hkb, h⟩
  · simp only [node1, rtr]; rw [h]; exact hp
  · simp only [node1, rtr]; rw [h]
    have hI := sim_node_key_intact pcall0 cparams crypto codec st tr qy id node
      key hinv hint hhq hnode e he _ _ hkb
    rcases (eb_nextNodeLocal_fields _ _ _ _ _ hI.2.2.1).2.2.2 with
      h' | ⟨pcrt, pval, h', -⟩
    · rw [h']; exact hp
    · rw [h']; rfl

theorem stepNode_viewProof_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (hnode : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (h1 : EntriesInState st.extra) (h2 : Dafny.IMap.Mem node key) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
        st rtr id
      node
    Dafny.IMap.Mem node1 key ∧
    ((node key).get!.vproof.isSome → (node1 key).get!.vproof =
        (node key).get!.vproof) := by
  intro rtr node1
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1 key)
  obtain ⟨hm, hor⟩ :=
      sim_node_key_step pcall0 cparams crypto codec st tr qy id node key e he h2
  refine ⟨hm, fun hp => ?_⟩
  rcases hor with h | ⟨ctx, l, hkb, h⟩
  · simp only [node1, rtr]; rw [h]
  · simp only [node1, rtr]; rw [h]
    have hI := sim_node_key_intact pcall0 cparams crypto codec st tr qy id node
      key hinv hint hhq hnode e he _ _ hkb
    rw [(eb_nextNodeLocal_fields _ _ _ _ _ hI.2.2.1).1]
    exact (eb_nextNodeViewProof_facts _ _ _ _ _).1 hp

theorem entryTr_unseal {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (id : NodeID) (kctx : EphemeralBroadcastAPI.Context)
    (kl : EnumeratedNetwork.LocalTransition Nonce)
    (hk : (entryTr pcall0 cparams crypto codec st tr qy key).base =
        .local_ id kctx kl) (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h4 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True)) :
    ∃ ctx l, tr.base = .local_ id ctx l ∧ kctx.unseal_ = ctx.unseal_ ∧
      kctx.checkTimedOut = ctx.checkTimedOut := by
  obtain ⟨ctx, l, htb, -, -⟩ :=
    entryTr_local_shape pcall0 cparams crypto codec st tr qy key id kctx kl hk
  rw [htb] at h4
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h4
  obtain ⟨-, hkc, -⟩ :=
    entryTr_local_ctx pcall0 cparams crypto codec st tr qy key id ctx l q
    htb h3 hq id kctx kl hk
  subst hkc
  exact ⟨ctx, l, htb, rfl, rfl⟩

theorem stepNode_precv_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum)
    (h1 : EntriesInState st.extra) (h2 : Dafny.IMap.Mem node key)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h4 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True)) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec
            pcall0) st rtr id
        node
    Dafny.IMap.Mem node1 key ∧
    ((node key).get!.precv.isSome → (node1 key).get!.precv =
        (node key).get!.precv) ∧
    ((node1 key).get!.precv.isSome ∧ (node key).get!.precv.isNone →
      match tr.base with
      | .local_ _ ctx _ =>
        (ctx.unseal_ (node1 key).get!.precv.get!.2 ()).isSome ∧
        (ctx.unseal_ (node1 key).get!.precv.get!.2 ()).get!.1 =
            (node1 key).get!.precv.get!.1
      | .global _ => False) := by
  intro rtr node1
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1 key)
  obtain ⟨hm, hor⟩ :=
      sim_node_key_step pcall0 cparams crypto codec st tr qy id node key e he h2
  refine ⟨hm, ?_, ?_⟩
  · intro hp
    rcases hor with h | ⟨ctx, l, hkb, h⟩
    · simp only [node1, rtr]; rw [h]
    · simp only [node1, rtr]; rw [h]
      exact (eb_nextNodeLocal_fields _ _ _ _ _
        (sim_node_key_not_retiring pcall0 cparams crypto codec st tr qy key id
            h3 h4 _ _ hkb _).2).2.1 hp
  · rintro ⟨hs, hn⟩
    rcases hor with h | ⟨kctx, kl, hkb, h⟩
    · simp only [node1, rtr] at hs; rw [h] at hs
      rw [Option.isNone_iff_eq_none] at hn; rw [hn] at hs; simp at hs
    · simp only [node1, rtr] at hs ⊢; rw [h] at hs ⊢
      obtain ⟨-, -, hpc, -⟩ :=
        eb_nextNodeLocal_fields (pcall0 (JoinProgram.codecAt codec key)) crypto
        (JoinProgram.codecAt codec key)
        (AbstractEphemeralBroadcast.proxy kctx.unseal_
          (pcall0 (JoinProgram.codecAt codec key)) crypto
            ⟨st.stable, st.delay, st.time, e,
              ProofBuilder.nodesOverNat st.nodes key⟩
          (node key).get!)
        (entryTr pcall0 cparams crypto codec st tr qy key)
        (sim_node_key_not_retiring pcall0 cparams crypto codec st tr qy key id
            h3 h4 _ _ hkb _).2
      rcases hpc with hpc | ⟨-, hpc, dest, ctx', l', hb', hf1, hf2⟩
      · rw [hpc] at hs
        rw [Option.isNone_iff_eq_none]
            at hn; simp [AbstractEphemeralBroadcast.proxy_old, hn] at hs
      · rw [hkb] at hb'
        simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
        obtain ⟨-, hc', -⟩ := hb'
        subst hc'
        obtain ⟨ctx, l, htb, hu, -⟩ :=
          entryTr_unseal pcall0 cparams crypto codec st tr qy key id
          kctx kl hkb h3 h4
        rw [htb]
        dsimp only
        rw [hpc, ← hu]
        exact ⟨hf1, hf2⟩

theorem stepNode_vproof_new {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (hnode : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (h1 : EntriesInState st.extra) (h2 : Dafny.IMap.Mem node key)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h4 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True))
    (hn : (node key).get!.vproof.isNone)
    (hs : (((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
      codec pcall0) st (simRtr pcall0 cparams crypto codec st tr qy) id node
        key).get!.vproof.isSome) :
    let v := (((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
      codec pcall0) st
      (simRtr pcall0 cparams crypto codec st tr qy) id node key).get!.vproof
    ∃ ctx l, tr.base = .local_ id ctx l ∧
      (AbstractEphemeralLog.ValidContextInterrupt ctx →
        (ctx.unseal_ v.get!.1 ()).isSome ∧
        v = some (v.get!.1, (ctx.unseal_ v.get!.1 ()).get!.1,
            (ctx.unseal_ v.get!.1 ()).get!.2)) := by
  intro v
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1 key)
  obtain ⟨-, hor⟩ :=
      sim_node_key_step pcall0 cparams crypto codec st tr qy id node key e he h2
  rcases hor with h | ⟨kctx, kl, hkb, h⟩
  · rw [h] at hs
    rw [Option.isNone_iff_eq_none] at hn; rw [hn] at hs; simp at hs
  · obtain ⟨ctx, l, htb, hu, -⟩ :=
      entryTr_unseal pcall0 cparams crypto codec st tr qy key id
      kctx kl hkb h3 h4
    refine ⟨ctx, l, htb, fun hvi => ?_⟩
    have hv : v = AbstractEphemeralBroadcast.nextNodeViewProof
        (pcall0 (JoinProgram.codecAt codec key))
        crypto (JoinProgram.codecAt codec key)
        (AbstractEphemeralBroadcast.proxy kctx.unseal_
          (pcall0 (JoinProgram.codecAt codec key)) crypto
            ⟨st.stable, st.delay, st.time, e,
              ProofBuilder.nodesOverNat st.nodes key⟩
          (node key).get!)
        (entryTr pcall0 cparams crypto codec st tr qy key) := by
      have hI :=
        sim_node_key_intact pcall0 cparams crypto codec st tr qy id node
        key hinv hint hhq hnode e he _ _ hkb
      simp only [v]; rw [h]; exact
          (eb_nextNodeLocal_fields _ _ _ _ _ hI.2.2.1).1
    have hvs : v.isSome := hs
    rw [← hu]
    rw [hv] at hvs ⊢
    obtain ⟨dest, ctx', l', hb', hor'⟩ :=
        (eb_nextNodeViewProof_facts _ _ _ _ _).2 ⟨hvs, hn⟩
    rw [hkb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
    obtain ⟨-, hc', -⟩ := hb'
    subst hc'
    rcases
        hor' with hm | ⟨val, proof, ocert, hint, heq⟩ | ⟨proof, hint, hsome, -⟩
    · exact hm
    · have hei :=
        entry_step_interrupt_aux pcall0 cparams crypto codec st tr qy key
        (by rw [htb]; exact h3) (by rw [htb] at h4; exact h4)
      simp only [htb, hkb, hint] at hei
      have hei1 := hei.1
      have hvc := hvi.2
      revert hei1 hvc
      cases ctx.interrupt () with
      | send num val' proof' ocert' =>
        intro hei1 hvc
        obtain ⟨-, hpf, hval, hoc⟩ := hei1
        simp only at hvc
        subst hpf hval hoc
        rw [heq, hu]
        simp [hvc]
      | _ => intro h _; exact h.elim
    · have hei :=
        entry_step_interrupt_aux pcall0 cparams crypto codec st tr qy key
        (by rw [htb]; exact h3) (by rw [htb] at h4; exact h4)
      simp only [htb, hkb, hint] at hei
      have hei2 := hei.2
      have hvc := hvi.1
      revert hei2 hvc
      cases ctx.interrupt () with
      | wake num proof' =>
        intro hei2 hvc
        obtain ⟨-, hpf⟩ := hei2
        simp only at hvc
        subst hpf
        rw [← hu] at hvc
        rw [hsome hvc]
        simp only [Option.get!_some]
        exact ⟨hvc, trivial⟩
      | _ => intro h _; exact h.elim

theorem stepNode_vproof_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (hnode : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (h1 : EntriesInState st.extra) (h2 : Dafny.IMap.Mem node key)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h4 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True)) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec
            pcall0) st rtr id
        node
    Dafny.IMap.Mem node1 key ∧
    ((node key).get!.vproof.isSome → (node1 key).get!.vproof =
        (node key).get!.vproof) ∧
    ((node1 key).get!.vproof.isSome ∧ (node key).get!.vproof.isNone →
      match tr.base with
      | .local_ _ _ _ => True
      | .global _ => False) ∧
    ((node1 key).get!.vproof.isSome ∧ (node key).get!.vproof.isNone →
      match tr.base with
      | .local_ _ ctx _ =>
        AbstractEphemeralLog.ValidContextInterrupt ctx
        → (ctx.unseal_ (node1 key).get!.vproof.get!.1 ()).isSome ∧
          (ctx.unseal_ (node1 key).get!.vproof.get!.1 ()).get!.1
            = (node1 key).get!.vproof.get!.2.1
      | .global _ => True) := by
  intro rtr node1
  obtain ⟨hm, hk⟩ :=
    stepNode_viewProof_aux pcall0 cparams crypto codec st tr qy id node key
    hinv hint hhq hnode h1 h2
  refine ⟨hm, hk, fun ⟨hs, hn⟩ => ?_, fun ⟨hs, hn⟩ => ?_⟩
  · obtain ⟨ctx, l, htb, -⟩ :=
      stepNode_vproof_new pcall0 cparams crypto codec st tr qy id node key
      hinv hint hhq hnode h1 h2 h3 h4 hn hs
    rw [htb]; trivial
  · obtain ⟨ctx, l, htb, hf⟩ :=
      stepNode_vproof_new pcall0 cparams crypto codec st tr qy id node key
      hinv hint hhq hnode h1 h2 h3 h4 hn hs
    rw [htb]
    intro hvi
    obtain ⟨hf1, hf2⟩ := hf hvi
    refine ⟨hf1, ?_⟩
    simp only [node1, rtr]
    conv_rhs => rw [hf2]
    rfl

theorem stepNode_viewProof_filter_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (hinv : InvarAt st)
    (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (hnode : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (h1 : EntriesInState st.extra) (h2 : Dafny.IMap.Mem node theEntry)
    (h4 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => False))
    (h5 : qy.isSome)
    (h6 : match tr.base with
      | .local_ _ ctx _ => AbstractEphemeralLog.ValidContextInterrupt ctx
      | .global _ => False) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec
            pcall0) st rtr id
        node
    match tr.base with
    | .local_ _ ctx _ =>
      let u := ctx.unseal_
      Dafny.IMap.Mem node1 theEntry ∧
      ((node theEntry).get!.vproof.isNone ∧
        (node1 theEntry).get!.vproof.isSome →
        let pf := (node1 theEntry).get!.vproof.get!.1
        (u pf ()).isSome ∧
        (node1 theEntry).get!.vproof =
          some (pf, (u pf ()).get!.1, (u pf ()).get!.2))
    | .global _ => True := by
  intro rtr node1
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · trivial
  · rw [htb] at h4 h6
    obtain ⟨hm, -⟩ :=
      stepNode_viewProof_aux pcall0 cparams crypto codec st tr qy
      id node theEntry hinv hint hhq hnode h1 h2
    refine ⟨hm, fun ⟨hn, hs⟩ => ?_⟩
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1 theEntry)
    obtain ⟨-, hor⟩ :=
        sim_node_key_step pcall0 cparams crypto codec st tr qy id node
        theEntry e he h2
    have hid : id = dest := by
      rcases hor with h | ⟨kctx, kl, hkb, -⟩
      · simp only [node1, rtr] at hs; rw [h] at hs
        rw [Option.isNone_iff_eq_none] at hn; rw [hn] at hs; simp at hs
      · obtain ⟨ctx', l', htb', -⟩ :=
          entryTr_local_shape pcall0 cparams crypto codec st tr qy
          theEntry id kctx kl hkb
        rw [htb] at htb'
        simp only [EnumeratedNetwork.Transition.local_.injEq] at htb'
        exact htb'.1.symm
    subst hid
    obtain ⟨ctx', l', htb', hf⟩ :=
      stepNode_vproof_new pcall0 cparams crypto codec st tr qy id node
      theEntry hinv hint hhq hnode h1 h2 h4 (by rw [htb]; exact h5) hn hs
    rw [htb] at htb'
    simp only [EnumeratedNetwork.Transition.local_.injEq] at htb'
    obtain ⟨-, hc, -⟩ := htb'
    subst hc
    exact hf h6

theorem stepNode_unstepped_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (h1 : EntriesInState st.extra)
    (h2 : ∀ num : SeqNum, Dafny.IMap.Mem node num)
    (h3 : let rtr := simRtr pcall0 cparams crypto codec st tr qy
      ¬ (match rtr.base with
          | .local_ dest _ _ => dest = id
          | .global _ => False)) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
        st rtr id node = node := by
  intro rtr
  funext key
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1 key)
  obtain ⟨hm, hor⟩ :=
      sim_node_key_step pcall0 cparams crypto codec st tr qy id node
      key e he (h2 key)
  rcases hor with h | ⟨kctx, kl, hkb, -⟩
  · obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (h2 key)
    simp only [rtr]
    rw [hn'] at h ⊢
    rw [hn] at h ⊢
    simp only [Option.get!_some] at h
    rw [h]
  · exfalso
    obtain ⟨ctx, l, htb, -, -⟩ :=
      entryTr_local_shape pcall0 cparams crypto codec st tr qy key id
      kctx kl hkb
    obtain ⟨c, hc, -⟩ :=
        simRtr_local pcall0 cparams crypto codec st tr qy id ctx l htb
    apply h3
    simp only [hc]

theorem entryTr_global_noop {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (dest : Nat) (ctx : EphemeralLogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ dest ctx l) (g : EnumeratedNetwork.GlobalTransition)
    (hk : (entryTr pcall0 cparams crypto codec st tr qy key).base = .global g) :
    g = .noop := by
  rw [entryTr_base] at hk
  obtain ⟨c, hc, -⟩ :=
      simRtr_local pcall0 cparams crypto codec st tr qy dest ctx l h
  rw [hc] at hk
  obtain ⟨c', hc'⟩ := wrapTransition_local crypto codec
    (ProofBuilder.treeOverNatContext0
        (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce))) st dest c l
  rw [hc'] at hk
  have hb := baseTransitionAt_local codec dest c' l key
  rw [hk] at hb
  exact hb

theorem eb_nextBase_byzantine {P M Nonce : Type}
    (pcall0 : Codec.Bytes M → AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (dest : Nat) (ctx : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : trk.base = .local_ dest ctx l)
    (hd : ¬ (dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome)) :
    AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto codec stk trk =
      stk.extra := by
  rw [AbstractEphemeralBroadcast.nextBase_old]
  rw [hb]
  simp only [hd, not_false_eq_true, ↓reduceIte]

theorem step_byzantine_local_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st)
    (h3 : match tr.base with
      | .local_ dest _ _ => ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome)
      | .global _ => False) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    st'.extra = st.extra ∧
    st'.nodes = st.nodes := by
  intro st'
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · rw [htb] at h3; exact h3.elim
  · rw [htb] at h3
    refine ⟨?_, ?_⟩
    · funext key
      have hx := simNext_extra_key_tr pcall0 cparams crypto codec st tr qy key
      have hmem :=
          (simNext_extra_key pcall0 cparams crypto codec st tr qy key).1
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 key)
      obtain ⟨e', he'⟩ :=
          Option.isSome_iff_exists.1 (hmem.2 (by simp [Dafny.IMap.Mem, he]))
      simp only [st']
      dsimp only at hx
      rw [he, he'] at hx
      rw [he, he']
      simp only at hx
      congr 1
      rcases hx with hx | ⟨hnn, hx⟩
      · exact hx
      · rw [hx]
        rcases hkb :
            (entryTr pcall0 cparams crypto codec st tr qy key).base with
          g | ⟨kd, kc, kl⟩
        · have :=
              entryTr_global_noop pcall0 cparams crypto codec st tr qy key dest
              ctx l htb g hkb
          subst this
          rw [hkb] at hnn
          exact hnn.elim
        · obtain ⟨ctx', l', htb', -, -⟩ :=
            entryTr_local_shape pcall0 cparams crypto codec st tr qy
            key kd kc kl hkb
          rw [htb] at htb'
          simp only [EnumeratedNetwork.Transition.local_.injEq] at htb'
          obtain ⟨hd, -, -⟩ := htb'
          subst hd
          apply eb_nextBase_byzantine _ _ _ _ _ _ kc kl hkb
          intro ⟨hl, hs⟩
          exact h3 (nodesOverNat_some st.nodes key _ hl hs)
    · have hshape := (next_shape
        (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra'
            crypto codec pcall0)
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node'
            crypto codec pcall0)
        st (simRtr pcall0 cparams crypto codec st tr qy)).2
      obtain ⟨c, hc, -⟩ :=
          simRtr_local pcall0 cparams crypto codec st tr qy dest ctx l htb
      rw [hc] at hshape
      have hn : st'.nodes = ProofBuilder.nextNodes
          ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
              codec pcall0) st
          (simRtr pcall0 cparams crypto codec st tr qy) := hshape.2
      rw [hn]
      apply List.ext_getElem (ProofBuilder.nextNodes_spec _ _ _)
      intro i hi1 hi2
      simp only [ProofBuilder.nextNodes, Dafny.Seq.gen, Fin.getElem_fin,
          List.getElem_ofFn]
      cases hni : st.nodes[i] with
      | none => rfl
      | some n =>
        dsimp only
        congr 1
        apply stepNode_unstepped_aux pcall0 cparams crypto codec
            st tr qy i n h1.1
        · intro num
          have hs : st.nodes[i]!.isSome := by
            rw [getElem!_pos st.nodes i hi2, hni]; rfl
          have := h1.2.1 i num ⟨hi2, hs⟩
          rw [getElem!_pos st.nodes i hi2, hni] at this
          exact this
        · simp only [hc]
          intro hdi
          subst hdi
          apply h3
          refine ⟨hi2, ?_⟩
          rw [getElem!_pos st.nodes _ hi2, hni]; rfl

theorem simNext_nodeAt {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (h : id < st.nodes.length ∧ st.nodes[id]!.isSome) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    id < st'.nodes.length ∧ st'.nodes[id]!.isSome ∧
    (st'.nodes[id]!.get! = st.nodes[id]!.get! ∨ st'.nodes[id]!.get! =
       ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
           codec pcall0) st
       (simRtr pcall0 cparams crypto codec st tr qy) id
         st.nodes[id]!.get!) := by
  intro st'
  obtain ⟨hl, hall⟩ := simNext_nodes pcall0 cparams crypto codec st tr qy
  obtain ⟨hs, hor⟩ := hall id h.1
  refine ⟨by rw [hl]; exact h.1, by rw [hs]; exact h.2, ?_⟩
  rcases hor h.2 with h' | ⟨-, h'⟩
  · exact Or.inl h'
  · exact Or.inr h'

theorem simNext_node_back {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (id : NodeID)
    (h : let st' := simNext pcall0 cparams crypto codec st tr qy
      id < st'.nodes.length ∧ st'.nodes[id]!.isSome) :
    id < st.nodes.length ∧ st.nodes[id]!.isSome := by
  obtain ⟨hl, hall⟩ := simNext_nodes pcall0 cparams crypto codec st tr qy
  have hid : id < st.nodes.length := by rw [← hl]; exact h.1
  obtain ⟨hs, -⟩ := hall id hid
  exact ⟨hid, by rw [← hs]; exact h.2⟩

theorem sim_node_key_mem_back {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum) (h : Dafny.IMap.Mem
      (((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
          codec pcall0) st
      (simRtr pcall0 cparams crypto codec st tr qy) id node) key) :
    Dafny.IMap.Mem node key :=
  ((sim_node_key pcall0 cparams crypto codec st tr qy id node key).1.1 h).2

theorem node_values_step_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (p : ViewValue × ViewProof) (h1 : EntriesInState st.extra)
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (NodeValueAt st.nodes p → NodeValueAt st'.nodes p) ∧
    (NodeValueAt st'.nodes p ∧ ¬ NodeValueAt st.nodes p →
      match tr.base with
      | .local_ _ ctx _ =>
          AbstractEphemeralLog.ValidContextValueAt p ctx.unseal_
      | .global _ => False) := by
  intro st'
  refine ⟨?_, ?_⟩
  · rintro ⟨id, k, hid, hs, hm, hp, hv1, hv2⟩
    obtain ⟨hid', hs', hor⟩ :=
        simNext_nodeAt pcall0 cparams crypto codec st tr qy id ⟨hid, hs⟩
    refine ⟨id, k, hid', hs', ?_⟩
    rcases hor with h | h
    · rw [h]; exact ⟨hm, hp, hv1, hv2⟩
    · rw [h]
      obtain ⟨hm1, hpe, -⟩ :=
        stepNode_precv_aux pcall0 cparams crypto codec st tr qy id
        st.nodes[id]!.get! k h1 hm ⟨hid, hs⟩ h2
      exact
          ⟨hm1, by rw [hpe hp]; exact hp, by
                    rw [hpe hp]; exact hv1, by rw [hpe hp]; exact hv2⟩
  · rintro ⟨⟨id, k, hid', hs', hm', hp', hv1, hv2⟩, hn⟩
    obtain ⟨hid, hs⟩ :=
        simNext_node_back pcall0 cparams crypto codec st tr qy id ⟨hid', hs'⟩
    obtain ⟨-, -, hor⟩ :=
        simNext_nodeAt pcall0 cparams crypto codec st tr qy id ⟨hid, hs⟩
    rcases hor with h | h
    · exfalso; apply hn
      rw [h] at hm' hp' hv1 hv2
      exact ⟨id, k, hid, hs, hm', hp', hv1, hv2⟩
    · rw [h] at hm' hp' hv1 hv2
      have hm :=
          sim_node_key_mem_back pcall0 cparams crypto codec st tr qy id _ k hm'
      obtain ⟨-, hpe, hnew⟩ :=
        stepNode_precv_aux pcall0 cparams crypto codec st tr qy id
        st.nodes[id]!.get! k h1 hm ⟨hid, hs⟩ h2
      have hpn : (st.nodes[id]!.get! k).get!.precv.isNone := by
        cases hpr : (st.nodes[id]!.get! k).get!.precv with
        | none => rfl
        | some x =>
          exfalso; apply hn
          have hps :
              (st.nodes[id]!.get! k).get!.precv.isSome := by rw [hpr]; rfl
          rw [hpe hps] at hp' hv1 hv2
          exact ⟨id, k, hid, hs, hm, hp', hv1, hv2⟩
      have := hnew ⟨hp', hpn⟩
      revert this
      cases tr.base with
      | local_ _ ctx _ =>
        intro ⟨hu1, hu2⟩
        obtain ⟨p1, p2⟩ := p
        simp only at hv1 hv2
        subst hv1 hv2
        exact ⟨hu1, hu2⟩
      | global _ => intro h; exact h

theorem node_proofs_step_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (p : ViewValue × ViewProof)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h1 : EntriesInState st.extra)
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (NodeProofAt st.nodes p → NodeProofAt st'.nodes p) ∧
    (NodeProofAt st'.nodes p ∧ ¬ NodeProofAt st.nodes p →
      match tr.base with
      | .local_ _ _ _ => True
      | .global _ => False) ∧
    (NodeProofAt st'.nodes p ∧ ¬ NodeProofAt st.nodes p →
      match tr.base with
      | .local_ _ ctx _ =>
        AbstractEphemeralLog.ValidContextInterrupt ctx
        → AbstractEphemeralLog.ValidContextValueAt p ctx.unseal_
      | .global _ => True) := by
  intro st'
  have hfresh : NodeProofAt st'.nodes p ∧ ¬ NodeProofAt st.nodes p →
      ∃ id k, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
        Dafny.IMap.Mem st.nodes[id]!.get! k ∧
        let node1 :=
          ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
              codec pcall0) st
          (simRtr pcall0 cparams crypto codec st tr qy) id st.nodes[id]!.get!
        (node1 k).get!.vproof.isSome ∧
          (st.nodes[id]!.get! k).get!.vproof.isNone ∧
        (node1 k).get!.vproof.get!.2.1 = p.1 ∧
          (node1 k).get!.vproof.get!.1 = p.2 := by
    rintro ⟨⟨id, k, hid', hs', hm', hp', hv1, hv2⟩, hn⟩
    obtain ⟨hid, hs⟩ :=
        simNext_node_back pcall0 cparams crypto codec st tr qy id ⟨hid', hs'⟩
    obtain ⟨-, -, hor⟩ :=
        simNext_nodeAt pcall0 cparams crypto codec st tr qy id ⟨hid, hs⟩
    rcases hor with h | h
    · exfalso; apply hn
      rw [h] at hm' hp' hv1 hv2
      exact ⟨id, k, hid, hs, hm', hp', hv1, hv2⟩
    · rw [h] at hm' hp' hv1 hv2
      have hm :=
          sim_node_key_mem_back pcall0 cparams crypto codec st tr qy id _ k hm'
      obtain ⟨-, hpe⟩ :=
        stepNode_viewProof_aux pcall0 cparams crypto codec st tr qy id
        st.nodes[id]!.get! k hinv hint hhq (nodeAt_some st id ⟨hid, hs⟩) h1 hm
      have hpn : (st.nodes[id]!.get! k).get!.vproof.isNone := by
        cases hpr : (st.nodes[id]!.get! k).get!.vproof with
        | none => rfl
        | some x =>
          exfalso; apply hn
          have hps :
              (st.nodes[id]!.get! k).get!.vproof.isSome := by rw [hpr]; rfl
          rw [hpe hps] at hp' hv1 hv2
          exact ⟨id, k, hid, hs, hm, hp', hv1, hv2⟩
      exact ⟨id, k, hid, hs, hm, hp', hpn, hv1, hv2⟩
  refine ⟨?_, fun hh => ?_, fun hh => ?_⟩
  · rintro ⟨id, k, hid, hs, hm, hp, hv1, hv2⟩
    obtain ⟨hid', hs', hor⟩ :=
        simNext_nodeAt pcall0 cparams crypto codec st tr qy id ⟨hid, hs⟩
    refine ⟨id, k, hid', hs', ?_⟩
    rcases hor with h | h
    · rw [h]; exact ⟨hm, hp, hv1, hv2⟩
    · rw [h]
      obtain ⟨hm1, hpe⟩ :=
        stepNode_viewProof_aux pcall0 cparams crypto codec st tr qy id
        st.nodes[id]!.get! k hinv hint hhq (nodeAt_some st id ⟨hid, hs⟩) h1 hm
      exact
          ⟨hm1, by rw [hpe hp]; exact hp, by
                    rw [hpe hp]; exact hv1, by rw [hpe hp]; exact hv2⟩
  · obtain ⟨id, k, hid, hs, hm, hp, hpn, -, -⟩ := hfresh hh
    exact (stepNode_vproof_aux pcall0 cparams crypto codec st tr qy id
      st.nodes[id]!.get! k hinv hint hhq (nodeAt_some st id ⟨hid, hs⟩) h1 hm
      ⟨hid, hs⟩ h2).2.2.1 ⟨hp, hpn⟩
  · obtain ⟨id, k, hid, hs, hm, hp, hpn, hv1, hv2⟩ := hfresh hh
    have := (stepNode_vproof_aux pcall0 cparams crypto codec st tr qy id
      st.nodes[id]!.get! k hinv hint hhq (nodeAt_some st id ⟨hid, hs⟩) h1 hm
      ⟨hid, hs⟩ h2).2.2.2 ⟨hp, hpn⟩
    revert this
    cases tr.base with
    | local_ _ ctx _ =>
      intro hf hvi
      obtain ⟨hu1, hu2⟩ := hf hvi
      obtain ⟨p1, p2⟩ := p
      simp only at hv1 hv2
      subst hv1 hv2
      exact ⟨hu1, hu2⟩
    | global _ => intro _; trivial

set_option linter.unusedSimpArgs false in
theorem commit_deadline_idempotent_aux
    (dl0 : Option Time) (wk : Option Time) (stable : Bool) (time : Time)
    (delay : Time) (delivered' : Bool) (pstable : Bool) (pstable' : Bool)
    (dsend : Option ViewValue) (newsend : Bool) :
    let d := AbstractEphemeralBroadcast.nextDeadline dl0 wk stable time delay
      delivered' pstable pstable' dsend newsend
    AbstractEphemeralLog.nextDeadline dl0 d stable time delay delivered'
      pstable' dsend newsend = d := by
  intro d
  simp only [d]
  generalize hD :
      AbstractEphemeralBroadcast.nextDeadline dl0 wk stable time delay
      delivered' pstable pstable' dsend newsend = D
  unfold AbstractEphemeralBroadcast.nextDeadline
    AbstractEphemeralBroadcast.ValidAcquireDeadline at hD
  unfold AbstractEphemeralLog.nextDeadline
      AbstractEphemeralLog.ValidAcquireDeadline
  unfold Time at *
  cases delivered' <;> cases pstable' <;> cases newsend <;> cases stable <;>
    cases dsend <;> cases dl0 <;> cases wk <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.isNone_none,
      Option.isNone_some,
      Option.get!_some, Bool.false_eq_true, false_and, and_false,
        true_and, and_true,
      not_true_eq_false, not_false_eq_true, ↓reduceIte] at hD ⊢ <;>
    (try split_ifs at hD) <;> subst hD <;>
    (try simp only [Option.isSome_none, Option.isSome_some, Option.get!_some,
      Bool.false_eq_true, false_and, and_false, true_and, ↓reduceIte]) <;>
    (try split_ifs) <;>
    (try simp only [Option.some.injEq, reduceCtorEq, Option.get!_some,
      Option.isSome_some, true_and] at *) <;>
    omega

theorem entry_queryValid_c {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (q : Query) (h :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt q)
    (k : SeqNum) (e : AbstractEphemeralBroadcast.ExtraState P)
    (he : st.extra k = some e) :
    AbstractEphemeralBroadcast.QueryValidHelper
      (pcall0 (JoinProgram.codecAt codec k)) crypto
      (JoinProgram.codecAt codec k)
      ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat st.nodes k⟩
      id (JoinProgram.eventFor k codec.dec evt) (q.fn k) := by
  obtain ⟨hm, hv⟩ := h k
  have : Dafny.IMap.get st.extra k hm = e := by
    have := Dafny.IMap.get_eq _ _ hm
    rw [he] at this
    exact (Option.some.inj this).symm
  rw [this] at hv
  exact hv

theorem cert_value_monotone_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (cert : ValueCertificate) (val : ViewValue)
    (h2 : interpretCertValue pcall0 codec (interpretPrivate st)
        cert = some val) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    interpretCertValue pcall0 codec (interpretPrivate st') cert = some val := by
  intro st'
  obtain ⟨v, e, hv, he, heq⟩ :=
      cert_value_route pcall0 codec st cert (by rw [h2]; rfl)
  obtain ⟨hm, -, hmono⟩ :=
      step_extra_key_base pcall0 cparams crypto codec st tr qy v.1
  obtain ⟨e', he'⟩ :=
      Option.isSome_iff_exists.1 (hm.2 (by simp [Dafny.IMap.Mem, he]))
  rw [he, he'] at hmono
  simp only at hmono
  rw [h2] at heq
  have hm' := hmono cert (by rw [← heq]; rfl)
  rw [← heq] at hm'
  unfold interpretCertValue
  simp only [interpretPrivate, hv, st', he']
  exact hm'.symm

theorem step_invar_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h : InvarAt st) :
    InvarAt (simNext pcall0 cparams crypto codec st tr qy) := by
  refine ⟨fun num => ?_, fun id num hh => ?_, fun num => ?_⟩
  · exact (step_extra_key_base pcall0 cparams crypto codec st tr qy num).1.2
        (h.1 num)
  · obtain ⟨hid, hs⟩ :=
        simNext_node_back pcall0 cparams crypto codec st tr qy id hh
    obtain ⟨-, -, hor⟩ :=
        simNext_nodeAt pcall0 cparams crypto codec st tr qy id ⟨hid, hs⟩
    rcases hor with h' | h'
    · rw [h']; exact h.2.1 id num ⟨hid, hs⟩
    · rw [h']
      exact (sim_node_key pcall0 cparams crypto codec st tr qy id _ num).1.2
        ⟨h.1 num, h.2.1 id num ⟨hid, hs⟩⟩
  · have h0 := step_extra_key_base pcall0 cparams crypto codec st tr qy num
    have hz := step_extra_key_base pcall0 cparams crypto codec st tr qy theEntry
    have hu := h.2.2 num
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h.1 num)
    obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (h.1 theEntry)
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (h0.1.2 (h.1 num))
    obtain ⟨e0', he0'⟩ := Option.isSome_iff_exists.1 (hz.1.2 (h.1 theEntry))
    have hp := h0.2.1
    have hp0 := hz.2.1
    rw [he, he'] at hp
    rw [he0, he0'] at hp0
    rw [he, he0] at hu
    simp only at hp hp0 hu ⊢
    rw [he', he0']
    simp only
    rw [hp, hp0, hu]

theorem cert_value_at_entry {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (st : State P) (num : SeqNum)
    (e : AbstractEphemeralBroadcast.ExtraState P) (he : st.extra num = some e)
    (cert : ValueCertificate) (val : ViewValue)
    (hc : (pcall0 (JoinProgram.codecAt codec num)).certx e.priv cert = some val)
    (hd : ((JoinProgram.codecAt codec num).dec cert.votedata).isSome) :
    interpretCertValue pcall0 codec (interpretPrivate st) cert = some val := by
  simp only [JoinProgram.codecAt, JoinProgram.decoderAt] at hd
  unfold interpretCertValue
  simp only [interpretPrivate]
  split at hd
  next kmsg hkm =>
    split at hd
    next hk1 =>
      rw [hkm]
      simp only [hk1, he]
      exact hc
    · simp at hd
  · simp at hd

theorem stepNode_prepare_certified_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (num : SeqNum)
    (h1 : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
        st.nodes[id]!.get! = node)
    (h5 : (match (generalizing := false) tr.base, qy with
      | .local_ dest _ _, some q =>
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
            st dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec
            pcall0) st rtr id
        node
    Dafny.IMap.Mem node num ∧ Dafny.IMap.Mem node1 num ∧
    ((node1 num).get!.pcert ≠ (node num).get!.pcert →
      (node1 num).get!.pcert.isSome ∧
      interpretCertValue pcall0 codec (interpretPrivate st)
        (node1 num).get!.pcert.get!.1
        = some (node1 num).get!.pcert.get!.2) := by
  intro rtr node1
  have hm : Dafny.IMap.Mem node num := by
    rw [← h3.2.2]; exact h1.2.1 id num ⟨h3.1, h3.2.1⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 num)
  obtain ⟨hm1, hor⟩ :=
      sim_node_key_step pcall0 cparams crypto codec st tr qy id node num e he hm
  refine ⟨hm, hm1, fun hne => ?_⟩
  rcases hor with h | ⟨kctx, kl, hkb, h⟩
  · exact absurd (by simp only [node1, rtr]; rw [h]) hne
  · simp only [node1, rtr] at hne ⊢
    rw [h] at hne ⊢
    have hnode : id < st.nodes.length ∧ st.nodes[id]! = some node := by
      have := nodeAt_some st id ⟨h3.1, h3.2.1⟩
      rw [h3.2.2] at this; exact this
    have hI := sim_node_key_intact pcall0 cparams crypto codec st tr qy id node
      num h1 hint hhq hnode e he _ _ hkb
    rcases (eb_nextNodeLocal_fields _ _ _ _ _ hI.2.2.1).2.2.2 with
      h' | ⟨pcrt, pval, h', hc⟩
    · exact absurd h' hne
    · rw [h']
      simp only [Option.isSome_some, Option.get!_some, true_and]
      simp only [AbstractEphemeralBroadcast.proxy_old] at hc
      obtain ⟨ctx, l, htb, -, -⟩ :=
        entryTr_local_shape pcall0 cparams crypto codec st tr qy num
        id kctx kl hkb
      rw [htb] at h5
      revert h5
      cases qy with
      | none => intro h5; exact h5.elim
      | some q =>
        intro h5
        have hq :=
            entry_queryValid_c pcall0 cparams crypto codec st id _ q h5 num e he
        have hdec := hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        exact cert_value_at_entry pcall0 codec st num e he pcrt pval hc
            (hdec pcrt (by rw [hc]; rfl))

theorem step_preparesCertified_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h2 : PreparesCertified pcall0 codec st) (h3 : ProofBuilder.QueryValidity
      crypto codec
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy) :
    PreparesCertified pcall0 codec
      (simNext pcall0 cparams crypto codec st tr qy) := by
  intro id num ⟨hid', hs', hm', hp'⟩
  obtain ⟨hid, hs⟩ :=
      simNext_node_back pcall0 cparams crypto codec st tr qy id ⟨hid', hs'⟩
  obtain ⟨-, -, hor⟩ :=
      simNext_nodeAt pcall0 cparams crypto codec st tr qy id ⟨hid, hs⟩
  have hold : (st.nodes[id]!.get! num).get!.pcert.isSome →
      Dafny.IMap.Mem st.nodes[id]!.get! num → interpretCertValue pcall0 codec
        (interpretPrivate (simNext pcall0 cparams crypto codec st tr qy))
        (st.nodes[id]!.get! num).get!.pcert.get!.1 =
        some (st.nodes[id]!.get! num).get!.pcert.get!.2 := fun hp hm =>
    cert_value_monotone_aux pcall0 cparams crypto codec st tr qy _ _
        (h2 id num ⟨hid, hs, hm, hp⟩)
  show interpretCertValue pcall0 codec _ _ = _
  rcases hor with h | h
  · rw [h] at hm' hp' ⊢
    exact hold hp' hm'
  · rw [h] at hm' hp' ⊢
    have hm :=
        sim_node_key_mem_back pcall0 cparams crypto codec st tr qy id _ num hm'
    by_cases heq :
        (((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
            codec pcall0) st
        (simRtr pcall0 cparams crypto codec st tr qy) id st.nodes[id]!.get!
          num).get!.pcert =
        (st.nodes[id]!.get! num).get!.pcert
    · rw [heq] at hp' ⊢
      exact hold hp' hm
    ·
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 num)
      obtain ⟨-, hor'⟩ :=
        sim_node_key_step pcall0 cparams crypto codec st tr qy id
        st.nodes[id]!.get! num e he hm
      rcases hor' with h' | ⟨kctx, kl, hkb, -⟩
      · exact absurd (by rw [h']) heq
      · obtain ⟨ctx, l, htb, -, -⟩ :=
          entryTr_local_shape pcall0 cparams crypto codec st tr qy num
          id kctx kl hkb
        obtain ⟨hq1, hq2⟩ := h3
        rw [htb] at hq1 hq2
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (hq1.1 ⟨hid, hs⟩)
        have hqv := hq2 q hq
        have h5 : (match (generalizing := false) tr.base, qy with
            | .local_ dest _ _, some q =>
              ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto
                  codec pcall0) st
                  dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
            | _, _ => False) := by
          rw [htb, hq]; exact hqv
        obtain ⟨-, -, hc⟩ :=
          stepNode_prepare_certified_aux pcall0 cparams crypto codec st tr qy id
          st.nodes[id]!.get! num h1 hint hhq ⟨hid, hs, rfl⟩ h5
        obtain ⟨-, hc⟩ := hc heq
        exact cert_value_monotone_aux pcall0 cparams crypto codec
            st tr qy _ _ hc

def LogContextStep {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) : Prop :=
  let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
    interpretNode st
  match tr.base with
  | .local_ dest ctx _ =>
    dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
    AbstractEphemeralLog.ValidContextNodes ast.nodes ctx.unseal_ ∧
    AbstractEphemeralLog.ValidContextExtra ast.extra ctx.unseal_ ∧
    AbstractEphemeralLog.ValidContextInterrupt ctx
  | .global _ => True

theorem entry_contextStep_at_u {P : Type} {M : Type}
    (codec : Codec.Bytes (Message M)) (st : State P) (key : SeqNum)
    (u : EphemeralLogAPI.UnsealQ) (h1 : InvarAt st)
    (h3 : AbstractEphemeralLog.ValidContextExtra (interpretExtra codec st) u) :
    (match st.extra key with
      | some e => AbstractEphemeralBroadcast.ValidContextExtra e u
      | none => True) ∧
    AbstractEphemeralBroadcast.ValidContextNodes
        (ProofBuilder.nodesOverNat st.nodes key) u := by
  have hv : ∀ p ∈ entryValues st.extra st.nodes,
      AbstractEphemeralLog.ValidContextValueAt p u := h3.2
  refine ⟨?_, ?_⟩
  · cases he : st.extra key with
    | none => trivial
    | some e =>
      rintro ⟨hs, hp⟩
      have := hv (e.send.get!.1, e.send.get!.2.get!)
          (Or.inl ⟨key, by simp [he, hs, hp]⟩)
      exact ⟨this.1, this.2.symm⟩
  · refine (AbstractEphemeralBroadcast.validContextNodes_iff _ _).2 ?_
    intro id ⟨hl, hs⟩ hvp
    obtain ⟨hid, hsi⟩ := nodesOverNat_some st.nodes key id hl hs
    have hm := h1.2.1 id key ⟨hid, hsi⟩
    obtain ⟨-, hat⟩ := nodesOverNat_at_q st.nodes key id hid hsi hm
    rw [hat] at hvp ⊢
    simp only [Option.get!_some] at hvp ⊢
    have := hv ((st.nodes[id]!.get! key).get!.vproof.get!.2.1,
      (st.nodes[id]!.get! key).get!.vproof.get!.1)
      (Or.inr (Or.inr ⟨id, key, hid, hsi, hm, hvp, rfl, rfl⟩))
    exact this.1

theorem nodesOverNat_is_some (nodes : List (Option Node))
    (k : SeqNum) (h : EntriesInNodes nodes) (i : Nat) :
    (ProofBuilder.nodesOverNat nodes k)[i]!.isSome = nodes[i]!.isSome := by
  by_cases hi : i < nodes.length
  · have hl : i < (ProofBuilder.nodesOverNat nodes k).length := by
      rw [← ProofBuilder.nodesOverNat_spec]; exact hi
    cases hs : nodes[i]!.isSome
    · rw [getElem!_pos _ i hl]
      rw [getElem!_pos _ i hi] at hs
      simp only [ProofBuilder.nodesOverNat, Dafny.Seq.gen, Fin.getElem_fin,
          List.getElem_ofFn]
      revert hs; cases nodes[i] <;> simp
    · obtain ⟨-, hat⟩ := nodesOverNat_at_q nodes k i hi hs (h i k ⟨hi, hs⟩)
      rw [hat]; rfl
  · have hl : ¬ i < (ProofBuilder.nodesOverNat nodes k).length := by
      rw [← ProofBuilder.nodesOverNat_spec]; exact hi
    rw [getElem!_neg _ i hl, getElem!_neg _ i hi]
    rfl

theorem semi_interpret_is_some {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (i : Nat) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.isSome =
      st.nodes[i]!.isSome := by
  by_cases hi : i < st.nodes.length
  · have hl : i <
        (ProofBuilder.semiInterpretNodes interpretNode codec st).length := by
      rw [ProofBuilder.semiInterpretNodes_spec]; exact hi
    rw [getElem!_pos _ i hl, getElem!_pos _ i hi]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.gen, Fin.getElem_fin,
      List.getElem_ofFn]
    cases st.nodes[i] <;> rfl
  · have hl : ¬ i <
        (ProofBuilder.semiInterpretNodes interpretNode codec st).length := by
      rw [ProofBuilder.semiInterpretNodes_spec]; exact hi
    rw [getElem!_neg _ i hl, getElem!_neg _ i hi]
    rfl

theorem logContextStep_of_honest {M P Nonce : Type}
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (abs : AbstractEphemeralLog.ExtraTransition (Private P))
    (h : AbstractEphemeralLog.HonestContextStep
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st) ({ base := tr.base, abs := abs } :
        AbstractEphemeralLog.Transition (Private P) Nonce)) :
    LogContextStep codec st tr := by
  unfold LogContextStep
  unfold AbstractEphemeralLog.HonestContextStep
    AbstractEphemeralLog.ContextStep at h
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · trivial
  · simp only [hb] at h
    intro _ hd
    apply h
    refine honestNode_iff_guard.2 ⟨?_, ?_⟩
    · simp only [ProofBuilder.semiInterpretStateExtra,
        ProofBuilder.semiInterpretNodes_spec]; exact hd.1
    · simp only [ProofBuilder.semiInterpretStateExtra]
      rw [semi_interpret_is_some]; exact hd.2

theorem leaderOk_agree {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (h1 : EntriesInNodes st.nodes)
    (hnr : AbstractEphemeralBroadcast.NoneRetiredNodes
        (ProofBuilder.nodesOverNat st.nodes theEntry))
    (e0 : AbstractEphemeralBroadcast.ExtraState P)
    (he0 : st.extra theEntry = some e0)
    (u : PreprepareAPI.UnsealQ) (pc : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (n : AbstractEphemeralBroadcast.Node) :
    (AbstractEphemeralBroadcast.proxy u pc crypto
      ⟨st.stable, st.delay, st.time, e0, ProofBuilder.nodesOverNat st.nodes
          theEntry⟩ n).leaderok = decide (AbstractEphemeralLog.LeaderOk
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)) := by
  simp only [AbstractEphemeralBroadcast.proxy_old,
    AbstractEphemeralLog.leaderOk_iff,
    ProofBuilder.semiInterpretStateExtra, AbstractEphemeralBroadcast.leader,
    AbstractEphemeralLog.leader]
  have hp : (interpretExtra codec st).params.leader0 = e0.params.leader0 ∧
      (interpretExtra codec st).params.view = e0.params.view := by
    have he00 : st.extra 0 = some e0 := he0
    simp [interpretExtra, interpretParams, he00]
  apply decide_eq_decide.mpr
  have key : ∀ i, (i < (ProofBuilder.nodesOverNat st.nodes theEntry).length ∧
      (ProofBuilder.nodesOverNat st.nodes theEntry)[i]!.isSome ∧
      ¬ (ProofBuilder.nodesOverNat st.nodes theEntry)[i]!.get!.retired) ↔
      (i < (ProofBuilder.nodesOverNat st.nodes theEntry).length ∧
      (ProofBuilder.nodesOverNat st.nodes theEntry)[i]!.isSome) :=
    fun i => ⟨fun h => ⟨h.1, h.2.1⟩, fun h =>
        ⟨h.1, h.2, ((AbstractEphemeralBroadcast.noneRetiredNodes_iff _).1 hnr) i
          h⟩⟩
  rw [key, hp.1, hp.2, ← ProofBuilder.nodesOverNat_spec,
    ProofBuilder.semiInterpretNodes_spec,
    nodesOverNat_is_some st.nodes theEntry h1, semi_interpret_is_some]

theorem eb_nextBase_pstable {P M Nonce : Type}
    (pcall0 : Codec.Bytes M → AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (kdest : Nat) (kctx : EphemeralBroadcastAPI.Context)
    (kl : EnumeratedNetwork.LocalTransition Nonce) (hb : trk.base = .local_ kdest kctx kl)
    (hps : stk.extra.pstable = true)
    (hto : ¬ kctx.checkTimedOut () = true) (hst : stk.stable = true ∨
      ¬ AbstractEphemeralBroadcast.PerturbProtocolStable
      (AbstractEphemeralBroadcast.proxy kctx.unseal_ (pcall0 codec) crypto stk
        stk.nodes[kdest]!.get!) trk) (hI : EntryIntactStep stk trk) :
    (AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto codec stk
        trk).pstable = true := by
  rw [AbstractEphemeralBroadcast.nextBase_old]
  rw [hb]
  dsimp only
  split
  · exact hps
  next hd =>
    obtain ⟨-, -, hR, -⟩ :=
        entryIntactStep_local stk trk hI kdest kctx kl hb (not_not.1 hd)
    unfold AbstractEphemeralBroadcast.nextExtra
    simp only [hb]
    simp only [decide_eq_true_eq]
    unfold AbstractEphemeralBroadcast.NextProtocolStable
    rw [hb]
    dsimp only
    split_ifs with hc
    · rcases hst with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exfalso; exact hc ⟨hps, hto, hR⟩

theorem perturb_agree {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (hint : EntriesIntact st)
    (dest : Nat) (ctx : EphemeralLogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (htb : tr.base = .local_ dest ctx l)
    (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome) (hq : qy.isSome)
    (e0 : AbstractEphemeralBroadcast.ExtraState P)
    (he0 : st.extra theEntry = some e0)
    (kctx : EphemeralBroadcastAPI.Context) (kl : EnumeratedNetwork.LocalTransition Nonce)
    (hkb : (entryTr pcall0 cparams crypto codec st tr qy theEntry).base =
        .local_ dest kctx kl)
    (abs : AbstractEphemeralLog.ExtraTransition (Private P)) :
    AbstractEphemeralBroadcast.PerturbProtocolStable
      (AbstractEphemeralBroadcast.proxy kctx.unseal_
        (pcall0 (JoinProgram.codecAt codec theEntry)) crypto
          ⟨st.stable, st.delay, st.time, e0, ProofBuilder.nodesOverNat
            st.nodes theEntry⟩
        (ProofBuilder.nodesOverNat st.nodes theEntry)[dest]!.get!)
      (entryTr pcall0 cparams crypto codec st tr qy theEntry) →
    AbstractEphemeralLog.PerturbProtocolStable
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
      ({ base := tr.base, abs := abs } : AbstractEphemeralLog.Transition
          (Private P) Nonce) := by
  intro hp
  simp only [AbstractEphemeralBroadcast.PerturbProtocolStable, hkb] at hp
  simp only [AbstractEphemeralLog.PerturbProtocolStable, htb]
  have hr := (sim_node_key_not_retiring pcall0 cparams crypto codec st tr qy
    theEntry dest hd (by rw [htb]; exact hq) kctx kl hkb st.time).1
  rcases hp with hp | hp | hp | hp
  · left
    rw [leaderOk_agree codec st h1.2.1
        (entry_intact_at_aux st theEntry h1 hint).2 e0 he0] at hp
    simpa using hp
  · exact absurd hp hr
  · right; left
    have : (interpretExtra codec st).send = e0.send := by
      have he00 : st.extra 0 = some e0 := he0
      simp [interpretExtra, entrySend, theEntry, he00]
    simp only [ProofBuilder.semiInterpretStateExtra, this]
    exact hp.2
  · right; right
    have hei :=
      entry_step_interrupt_aux pcall0 cparams crypto codec st tr qy theEntry
      (by rw [htb]; exact hd) hq
    simp only [htb, hkb] at hei
    obtain ⟨-, hsend⟩ := hp
    have hei1 := hei.1
    revert hsend hei1
    cases kctx.interrupt () with
    | send v p o =>
      intro _ hei1
      revert hei1
      cases ctx.interrupt () <;> simp
    | _ => intro h; exact h.elim

theorem step_entryStable_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (hint : EntriesIntact st)
    (dest : Nat) (ctx : EphemeralLogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (htb : tr.base = .local_ dest ctx l)
    (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome) (hq : qy.isSome)
    (hps : EntryStable st.extra) (hto : ¬ ctx.checkTimedOut () = true)
    (abs : AbstractEphemeralLog.ExtraTransition (Private P))
    (hst : st.stable = true ∨ ¬ AbstractEphemeralLog.PerturbProtocolStable
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
      ({ base := tr.base, abs := abs } : AbstractEphemeralLog.Transition
          (Private P) Nonce)) :
    EntryStable (simNext pcall0 cparams crypto codec st tr qy).extra := by
  have hx := simNext_extra_key_tr pcall0 cparams crypto codec st tr qy theEntry
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (h1.1 theEntry)
  obtain ⟨e0', he0'⟩ := Option.isSome_iff_exists.1
    ((step_extra_key_base pcall0 cparams crypto codec st tr qy theEntry).1.2
        (h1.1 theEntry))
  dsimp only at hx
  rw [he0, he0'] at hx
  have hps0 : e0.pstable = true := by
    have := hps; unfold EntryStable at this; rw [he0] at this; exact this
  unfold EntryStable
  rw [he0']
  simp only at hx ⊢
  rcases hx with hx | ⟨hnn, hx⟩
  · rw [hx]; exact hps0
  · rw [hx]
    rcases hkb :
        (entryTr pcall0 cparams crypto codec st tr qy theEntry).base with
      g | ⟨kd, kctx, kl⟩
    · have :=
          entryTr_global_noop pcall0 cparams crypto codec st tr qy theEntry dest
          ctx l htb g hkb
      subst this; rw [hkb] at hnn; exact hnn.elim
    · obtain ⟨ctx', l', htb', -, -⟩ :=
        entryTr_local_shape pcall0 cparams crypto codec st tr qy
        theEntry kd kctx kl hkb
      rw [htb] at htb'
      simp only [EnumeratedNetwork.Transition.local_.injEq] at htb'
      obtain ⟨hkd, hc, -⟩ := htb'
      subst hkd hc
      by_cases hdk :
          dest < (ProofBuilder.nodesOverNat st.nodes theEntry).length ∧
          (ProofBuilder.nodesOverNat st.nodes theEntry)[dest]!.isSome
      · obtain ⟨ctx'', l'', htb'', hu, hto'⟩ :=
          entryTr_unseal pcall0 cparams crypto codec st tr qy
          theEntry dest kctx kl hkb hd (by rw [htb]; exact hq)
        rw [htb] at htb''
        simp only [EnumeratedNetwork.Transition.local_.injEq] at htb''
        obtain ⟨-, hc, -⟩ := htb''
        subst hc
        apply eb_nextBase_pstable _ _ _ _ _ dest kctx kl hkb hps0
          (by rw [hto']; exact hto) ?_
          (entryIntactStep_of pcall0 cparams crypto codec st tr qy
            theEntry h1 hint (honestQuery_of_some st tr qy hq) e0 he0)
        rcases hst with h | h
        · exact Or.inl h
        · exact Or.inr (fun hp =>
            h (perturb_agree pcall0 cparams crypto codec st tr qy h1 hint dest
            ctx l htb hd hq e0 he0 kctx kl hkb abs hp))
      · rw [eb_nextBase_byzantine _ _ _ _ _ dest kctx kl hkb hdk]
        exact hps0

theorem step_entryStable_global {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st)
    (g : EnumeratedNetwork.GlobalTransition) (htb : tr.base = .global g) :
    EntryStable (simNext pcall0 cparams crypto codec st tr qy).extra ↔
      EntryStable st.extra := by
  have hx := simNext_extra_key_tr pcall0 cparams crypto codec st tr qy theEntry
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (h1.1 theEntry)
  obtain ⟨e0', he0'⟩ := Option.isSome_iff_exists.1
    ((step_extra_key_base pcall0 cparams crypto codec st tr qy theEntry).1.2
        (h1.1 theEntry))
  dsimp only at hx
  rw [he0, he0'] at hx
  unfold EntryStable
  rw [he0, he0']
  simp only at hx ⊢
  rcases hx with hx | ⟨-, hx⟩
  · rw [hx]
  · rw [hx]
    rw [AbstractEphemeralBroadcast.nextBase_old]
    rw [entryTr_base_global pcall0 cparams crypto codec st tr qy theEntry g htb]

theorem step_entry_flags_aux {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (hlc : LogContextStep codec st tr)
    (h1 : InvarAt st) (hint : EntriesIntact st)
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True))
    (h3 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
    let atrabs := interpretTransition pcall0 cparams crypto codec st tr qy
    let atr : AbstractEphemeralLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := atrabs }
    let res :=
        AbstractEphemeralLog.nextExtra ((interpretPrivateCall pcall0) codec)
        crypto codec ast atr
    res.pstable = (interpretExtra codec st').pstable := by
  intro st' ast atrabs atr res
  have hX : atrabs.pstable = (interpretExtra codec st').pstable := rfl
  have hres : res.pstable = (match tr.base with
      | .local_ _ ctx _ =>
        if ast.extra.pstable = true ∧ ¬ ctx.checkTimedOut () = true then
          (st.stable || !decide
            (AbstractEphemeralLog.PerturbProtocolStable ast atr) ||
            atrabs.pstable)
        else atrabs.pstable
      | .global _ => ast.extra.pstable) := rfl
  rw [hres, hX]
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · simp only [ast, ProofBuilder.semiInterpretStateExtra, interpretExtra]
    exact decide_eq_decide.mpr
      (step_entryStable_global pcall0 cparams crypto codec st tr
          qy h1 g htb).symm
  · rw [htb] at h2 h3
    dsimp only
    split_ifs with hc
    · cases hX' : (interpretExtra codec st').pstable
      · simp only [Bool.or_false]
        by_contra hne
        obtain ⟨hps, hto⟩ := hc
        have hps' : EntryStable st.extra := by
          simpa [ast, ProofBuilder.semiInterpretStateExtra, interpretExtra]
              using hps
        have hstab : st.stable = true ∨
            ¬ AbstractEphemeralLog.PerturbProtocolStable ast atr := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false',
            decide_eq_true_eq, not_and] at hne
          by_cases hs : st.stable = true
          · exact Or.inl hs
          · exact Or.inr (hne (by simpa using hs))
        have :=
          step_entryStable_local pcall0 cparams crypto codec st tr qy h1 hint
          dest ctx l htb h3 h2 hps' hto atrabs hstab
        have hX'' : (interpretExtra codec st').pstable = true := by
          simp only [interpretExtra, decide_eq_true_eq]; exact this
        rw [hX''] at hX'
        exact Bool.noConfusion hX'
      · simp
    · rfl

theorem simNext_extra_key_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (key : SeqNum)
    (dest : Nat) (ctx : EphemeralLogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (htb : tr.base = .local_ dest ctx l)
    (e : AbstractEphemeralBroadcast.ExtraState P) (he : st.extra key = some e)
    (kdest : Nat) (kctx : EphemeralBroadcastAPI.Context)
    (kl : EnumeratedNetwork.LocalTransition Nonce)
    (hkb : (entryTr pcall0 cparams crypto codec st tr qy key).base =
        .local_ kdest kctx kl) :
    (simNext pcall0 cparams crypto codec st tr qy).extra key = some
        (AbstractEphemeralBroadcast.nextBase
        (pcall0 (JoinProgram.codecAt codec key)) crypto
        (JoinProgram.codecAt codec key) ⟨st.stable, st.delay, st.time, e,
            ProofBuilder.nodesOverNat st.nodes key⟩
        (entryTr pcall0 cparams crypto codec st tr qy key)) := by
  have hshape :=
    (next_shape   (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto codec pcall0)
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
    st (simRtr pcall0 cparams crypto codec st tr qy)).2
  obtain ⟨c, hc, -⟩ :=
      simRtr_local pcall0 cparams crypto codec st tr qy dest ctx l htb
  rw [hc] at hshape
  have hx : (simNext pcall0 cparams crypto codec st tr qy).extra =
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
        codec pcall0) st
        (simRtr pcall0 cparams crypto codec st tr qy) := hshape.1
  rw [hx]
  have hdef : ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
        codec pcall0) st (simRtr pcall0 cparams crypto codec st tr qy) key =
      if h : Dafny.IMap.Mem st.extra key then
        some
          (ProofBuilder.treeOverNatVertexExtraKey
            (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
            (Nonce := Nonce)) crypto codec pcall0 st
            (simRtr pcall0 cparams crypto codec st tr qy)
          (Dafny.IMap.get st.extra key h) key)
      else none := rfl
  have hm : Dafny.IMap.Mem st.extra key := by simp [Dafny.IMap.Mem, he]
  have hg : Dafny.IMap.get st.extra key hm = e := by
    have := Dafny.IMap.get_eq _ _ hm; rw
        [he] at this; exact (Option.some.inj this).symm
  rw [hdef]
  simp only [hm, dite_true, hg]
  congr 1
  unfold ProofBuilder.treeOverNatVertexExtraKey
  have hT : (entryTr pcall0 cparams crypto codec st tr qy key) =
      (JoinNetwork.transitionAt codec
      { base := ProofBuilder.wrapTransition crypto codec
          { iter := [], kctx := ProofBuilder.overNatContext0
                (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
                (Nonce := Nonce)) } st
                (simRtr pcall0 cparams crypto codec st tr qy).base,
        abs := (simRtr pcall0 cparams crypto codec st tr qy).abs } key) := rfl
  rw [hT] at hkb ⊢
  dsimp only
  rw [hkb]
  rfl

theorem eb_nextBase_send_honest {P M Nonce : Type}
    (pcall0 : Codec.Bytes M → AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (dest : Nat) (ctx : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : trk.base = .local_ dest ctx l)
    (hd : dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome)
    (hh : AbstractEphemeralBroadcast.HonestSendTransitionOk
      (AbstractEphemeralBroadcast.proxy ctx.unseal_ (pcall0 codec) crypto stk
        stk.nodes[dest]!.get!) trk) (val : ViewValue) (proof : ViewProof)
    (ocert : Option ValueCertificate)
    (hi : ctx.interrupt () = .send val proof ocert)
    (hI : EntryIntactStep stk trk) :
    (AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto codec
      stk trk).send = some (val, some proof) := by
  have hs : stk.extra.send = none := by
    have := hh
    simp only [AbstractEphemeralBroadcast.HonestSendTransitionOk, hb] at this
    obtain ⟨-, -, -, hn, -⟩ := this
    simpa [AbstractEphemeralBroadcast.proxy_old] using hn
  rw [AbstractEphemeralBroadcast.nextBase_old]
  rw [hb]
  dsimp only
  simp only [hd, not_true_eq_false, and_self, ↓reduceIte]
  obtain ⟨-, -, hR, -⟩ := entryIntactStep_local stk trk hI dest ctx l hb hd
  unfold AbstractEphemeralBroadcast.nextExtra
  simp only [hb, hh, ↓reduceIte, hi]
  simp only [proxy_time, hR, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  unfold AbstractEphemeralBroadcast.nextSend
  simp only [proxy_extra, hs, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Option.get!_some]

theorem leader_agree {P : Type} (st : State P)
    (e0 : AbstractEphemeralBroadcast.ExtraState P)
    (he0 : st.extra theEntry = some e0) (n : Nat) :
    AbstractEphemeralBroadcast.leader e0.params n =
      AbstractEphemeralLog.leader (interpretParams st.extra) n := by
  have he00 : st.extra 0 = some e0 := he0
  simp [AbstractEphemeralBroadcast.leader, AbstractEphemeralLog.leader,
      interpretParams, he00]

theorem leaderOk_concrete {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (h1 : EntriesInNodes st.nodes)
    (hnr : AbstractEphemeralBroadcast.NoneRetiredNodes
        (ProofBuilder.nodesOverNat st.nodes theEntry))
    (e0 : AbstractEphemeralBroadcast.ExtraState P)
    (he0 : st.extra theEntry = some e0)
    (u : PreprepareAPI.UnsealQ) (pc : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (n : AbstractEphemeralBroadcast.Node) :
    (AbstractEphemeralBroadcast.proxy u pc crypto
      ⟨st.stable, st.delay, st.time, e0, ProofBuilder.nodesOverNat st.nodes
          theEntry⟩ n).leaderok = decide
      (AbstractEphemeralLog.leader (interpretParams st.extra) st.nodes.length <
      st.nodes.length ∧
      st.nodes[AbstractEphemeralLog.leader (interpretParams st.extra)
          st.nodes.length]!.isSome) := by
  rw [leaderOk_agree codec st h1 hnr e0 he0]
  apply decide_eq_decide.mpr
  simp only [AbstractEphemeralLog.leaderOk_iff,
    ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes_spec, semi_interpret_is_some]
  rfl

theorem step_entrySend_origin_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True))
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True))
    (h3 : Dafny.IMap.Mem st.extra theEntry)
    (h4 : EntriesInNodes st.nodes)
    (h5 : (entrySend st.extra).isNone) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let params := interpretParams st.extra
    let leader := AbstractEphemeralLog.leader params st.nodes.length
    let leaderok := leader < st.nodes.length ∧ st.nodes[leader]!.isSome
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    ((entrySend st'.extra).isSome →
      match tr.base with
      | .local_ dest ctx l =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
        (((match l with | .interrupt => True | _ => False) ∧
          dest = leader ∧ leaderok ∧
          (match ctx.interrupt () with
            | .send num val proof _ =>
              num = theEntry ∧
              entrySend st'.extra = some (val, some proof)
            | _ => False)) ∨
         ((match l with | .message _ _ _ _ => True | _ => False) ∧ ¬ leaderok ∧
          ¬ ctx.checkTimedOut () ∧
          (match evt with
            | .message msg sigs =>
              let pp := (interpretPrivateCall pcall0 codec).pproof
                ctx.unseal_ (interpretPrivate st) dest msg sigs
              pp.isSome ∧
              (ctx.unseal_ pp.get! ()).isSome ∧
              entrySend st'.extra = some ((ctx.unseal_ pp.get! ()).get!.1, none)
            | _ => False)))
      | .global _ => False) ∧
    (match tr.base with
      | .local_ dest ctx l =>
        (match l with | .interrupt => True | _ => False) ∧
        dest = leader ∧ leaderok ∧
        (match ctx.interrupt () with
          | .send num _ _ _ => num = theEntry
          | _ => False)
        → match ctx.interrupt () with
          | .send _ val proof _ => entrySend st'.extra = some (val, some proof)
          | _ => True
      | .global _ => True) := by
  intro st' params leader leaderok evt
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 h3
  have hs0 : e0.send = none := by
    have := h5; unfold entrySend at this; rw [he0] at this; simpa using this
  have hes : ∀ e', st'.extra theEntry = some e' →
      entrySend st'.extra = e'.send := by
    intro e' he'; unfold entrySend; rw [he']
  refine ⟨fun hsome => ?_, ?_⟩
  ·
    have hx :=
        simNext_extra_key_tr pcall0 cparams crypto codec st tr qy theEntry
    dsimp only at hx
    rw [he0] at hx
    cases he' : st'.extra theEntry with
    | none =>
       exfalso; unfold entrySend at hsome; rw [he'] at hsome; simp at hsome
    | some e' =>
      rw [he'] at hx
      rw [hes e' he'] at hsome ⊢
      simp only at hx
      rcases hx with hx | ⟨-, hx⟩
      · rw [hx, hs0] at hsome; simp at hsome
      · rw [hx] at hsome ⊢
        obtain ⟨kdest, kctx, kl, hkb, hkd1, hkd2, hor⟩ :=
          eb_nextBase_send_new pcall0 crypto _ _ _
          (entryIntactStep_of pcall0 cparams crypto codec st tr qy theEntry hinv
              hint hhq e0 he0)
          hs0 hsome
        obtain ⟨ctx, l, htb, -, -⟩ :=
          entryTr_local_shape pcall0 cparams crypto codec st tr qy
          theEntry kdest kctx kl hkb
        rw [htb] at h1 h2 ⊢
        refine ⟨h1.1, h1.2, ?_⟩
        obtain ⟨ctx', l', htb', hu, hto⟩ :=
          entryTr_unseal pcall0 cparams crypto codec st tr qy
          theEntry kdest kctx kl hkb h1 (by rw [htb]; exact h2)
        rw [htb] at htb'
        simp only [EnumeratedNetwork.Transition.local_.injEq] at htb'
        obtain ⟨-, hc', -⟩ := htb'
        subst hc'
        have hlen : (ProofBuilder.nodesOverNat st.nodes theEntry).length =
            st.nodes.length := (ProofBuilder.nodesOverNat_spec _ _).symm
        have hlok := leaderOk_concrete codec st h4
          (entry_intact_at_aux st theEntry hinv hint).2 e0 he0 kctx.unseal_
          (pcall0 (JoinProgram.codecAt codec theEntry)) crypto
          (ProofBuilder.nodesOverNat st.nodes theEntry)[kdest]!.get!
        rcases hor with ⟨hH, val, proof, ocert, hint, hsend⟩
                         | ⟨hnH, hM, msg, sigs, hev, hsend⟩
        · left
          have hH' := hH
          simp only [AbstractEphemeralBroadcast.HonestSendTransitionOk, hkb]
              at hH'
          obtain ⟨hkl, hld, hlok', -, -⟩ := hH'
          have hzs :=
            (entry_zero_stepped_aux pcall0 cparams crypto codec st tr qy
            (by rw [htb]; exact h1) h2).2.1
          rw [hkb, htb] at hzs
          obtain ⟨-, -, -, hint'⟩ := hzs
          refine ⟨hint'.1 hkl, ?_, ?_, ?_⟩
          · rw [hld]
            simp only [AbstractEphemeralBroadcast.proxy_old, hlen]
            exact leader_agree st e0 he0 _
          · rw [hlok] at hlok'
            exact of_decide_eq_true hlok'
          · have hei := entry_step_interrupt_aux pcall0 cparams crypto codec
              st tr qy theEntry (by rw [htb]; exact h1) h2
            simp only [htb, hkb, hint] at hei
            have hei1 := hei.1
            revert hei1
            cases ctx.interrupt () with
            | send num val' proof' ocert' =>
              rintro ⟨hn, hp, hv, -⟩
              subst hp hv
              exact ⟨hn, hsend⟩
            | _ => intro h; exact h.elim
        · right
          have hM' := hM
          simp only [AbstractEphemeralBroadcast.MaliciousSendTransitionOk, hkb]
              at hM'
          obtain ⟨hkl, hnlok, -, -, hnto, hpp⟩ := hM'
          cases kl with
          | message created src m presigs =>
            obtain ⟨ctx2, l2, htb2, -, hmsg⟩ :=
              entryTr_local_shape pcall0 cparams crypto codec st tr qy
              theEntry kdest kctx _ hkb
            obtain ⟨hl, hdec⟩ := hmsg created src m presigs rfl
            rw [htb] at htb2
            simp only [EnumeratedNetwork.Transition.local_.injEq] at htb2
            obtain ⟨-, -, hl2⟩ := htb2
            subst hl2
            subst hl
            rw [hkb] at hev
            simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq]
                at hev
            obtain ⟨hmm, hsg⟩ := hev
            subst hmm hsg
            have hevt :
                evt = .message m (EnumeratedNetwork.signMessages crypto presigs src) := by
              simp only [evt, htb]; rfl
            refine ⟨trivial, ?_, ?_, ?_⟩
            · intro hlk
              apply hnlok
              rw [hlok]
              exact decide_eq_true hlk
            · rw [← hto]; exact hnto
            · rw [hevt]
              simp only [EnumeratedNetwork.transitionEvent] at hpp
              have hpp_eq :
                  (interpretPrivateCall pcall0 codec).pproof ctx.unseal_
                  (interpretPrivate st) kdest m
                    (EnumeratedNetwork.signMessages crypto presigs src) =
                  (pcall0 (JoinProgram.codecAt codec theEntry)).pproof
                    kctx.unseal_ e0.priv kdest m
                    (EnumeratedNetwork.signMessages crypto presigs src) := by
                show interpretPreprepareProof pcall0 codec _ _ _ _ _ = _
                unfold interpretPreprepareProof
                revert hdec
                cases hd : codec.dec m with
                | none => intro h; exact h.elim
                | some v =>
                  intro hv
                  simp only at hv
                  simp only [interpretPrivate, hv, he0, hu]
              dsimp only
              rw [hpp_eq, ← hu]
              simp only [AbstractEphemeralBroadcast.proxy_old] at hpp hsend
              exact ⟨hpp.1, hpp.2, hsend⟩
          | _ => exact hkl.elim
  · rcases htb : tr.base with g | ⟨dest, ctx, l⟩
    · trivial
    · rintro ⟨hl, hd, hlk, hsnd⟩
      rw [htb] at h1 h2
      have hz := entry_zero_interrupted_aux pcall0 cparams crypto codec st tr qy
        (by rw [htb]; cases l <;> simp_all) (by rw [htb]; exact h1) h2
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h2
      subst hq
      simp only [htb] at hz
      obtain ⟨hkb, -⟩ := hz
      cases l with
      | interrupt =>
        revert hsnd
        cases hci : ctx.interrupt () with
        | send num val proof ocert =>
          intro hnum
          simp only at hnum
          have hlen : (ProofBuilder.nodesOverNat st.nodes theEntry).length =
              st.nodes.length := (ProofBuilder.nodesOverNat_spec _ _).symm
          have hdk :
              dest < (ProofBuilder.nodesOverNat st.nodes theEntry).length ∧
              (ProofBuilder.nodesOverNat st.nodes theEntry)[dest]!.isSome := by
            rw [hlen, nodesOverNat_is_some st.nodes theEntry h4]; exact h1
          set kctx := (EphemeralLogImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).kctx
              theEntry with hkctx
          have hki : kctx.interrupt () = .send val proof ocert := by
            simp only [kctx, EphemeralLogImplementation.context,
                       EphemeralLogImplementation.contextMap,
              EphemeralLogImplementation.interruptContext, hci,
                hnum, ↓reduceIte]
          have hH : AbstractEphemeralBroadcast.HonestSendTransitionOk
              (AbstractEphemeralBroadcast.proxy kctx.unseal_
                (pcall0 (JoinProgram.codecAt codec theEntry)) crypto
                  ⟨st.stable, st.delay, st.time, e0, ProofBuilder.nodesOverNat
                    st.nodes theEntry⟩
                (ProofBuilder.nodesOverNat st.nodes theEntry)[dest]!.get!)
              (entryTr pcall0 cparams crypto codec st tr (some q)
                  theEntry) := by
            simp only [AbstractEphemeralBroadcast.HonestSendTransitionOk, hkb]
            refine ⟨trivial, ?_, ?_, ?_, ?_⟩
            · simp only [AbstractEphemeralBroadcast.proxy_old, hlen]
              rw [hd]; exact (leader_agree st e0 he0 _).symm
            · rw [leaderOk_concrete codec st h4
                  (entry_intact_at_aux st theEntry hinv hint).2 e0 he0]
              exact decide_eq_true hlk
            · simp [AbstractEphemeralBroadcast.proxy_old, hs0]
            · have hki' := hki
              simp only [kctx, htb] at hki'
              rw [hki']; trivial
          have hx :=
            simNext_extra_key_local pcall0 cparams crypto codec st tr (some q)
            theEntry dest ctx .interrupt htb e0 he0 dest kctx .interrupt hkb
          unfold entrySend
          rw [hx]
          simp only
          exact eb_nextBase_send_honest pcall0 crypto _ _ _ dest kctx .interrupt
            hkb hdk hH val proof ocert hki
              (entryIntactStep_of pcall0 cparams crypto codec st tr
              (some q) theEntry hinv hint hhq e0 he0)
        | _ => intro h; exact h.elim
      | _ => exact hl.elim

theorem eb_nextNodeLocal_ccert {P M Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractEphemeralBroadcast.StateProxy P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (dest : Nat) (ctx : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : trk.base = .local_ dest ctx l)
    (hI : ¬ AbstractEphemeralBroadcast.Retiring sp.time trk ∧
      AbstractEphemeralBroadcast.RetireOk sp.node trk) :
    let r := AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp trk
    let crto := AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec
      ctx.unseal_ pcall sp.xz.csend sp.size sp.extra.priv sp.node dest
        (EnumeratedNetwork.transitionEvent crypto trk.base)
    (sp.node.ccert.isSome → r.ccert = sp.node.ccert) ∧
    (r.ccert.isSome ∧ sp.node.ccert.isNone →
      crto ∧ sp.extra.send.isSome ∧ r.ccert.get!.2 = sp.extra.send.get!.1) ∧
    (crto ∧ sp.extra.send.isSome → r.ccert.isSome) ∧
    (sp.node.ccert.isNone ∧ sp.extra.send.isNone → r.ccert.isNone) := by
  intro r crto
  simp only [r, crto]
  generalize hr :
      AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp trk = res
  unfold AbstractEphemeralBroadcast.nextNodeLocal at hr
  unfold AbstractEphemeralBroadcast.nextNodeRule at hr
  dsimp only at hr
  simp only [hI.1, ↓reduceIte] at hr
  simp only [hb] at hr
  generalize hC :
    AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec ctx.unseal_ pcall
    sp.xz.csend sp.size sp.extra.priv sp.node dest
    (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l)) =
      C at hr
  have hC' :
    AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec ctx.unseal_ pcall
    sp.xz.csend sp.size sp.extra.priv sp.node dest
      (EnumeratedNetwork.transitionEvent crypto trk.base) = C := by
    rw [hb]; exact hC
  rw [hC']
  have hCnone : C → sp.node.ccert.isNone := by
    intro hc
    rw [← hC] at hc
    simp only [AbstractEphemeralBroadcast.CommitReceiveTransitionOk] at hc
    split at hc
    · exact hc.2.2.2.2.2
    · exact hc.elim
  by_cases hc : C
  · simp only [hc, ↓reduceIte] at hr
    have hcn := hCnone hc
    split at hr
    · split at hr
      · subst hr
        refine ⟨fun h => by rw [Option.isNone_iff_eq_none] at hcn; rw [hcn] at h; simp at h,
          fun ⟨h1, _⟩ => ⟨hc, ?_⟩, fun ⟨_, hs⟩ => by simp [hs],
                                                                                           fun ⟨_, hs⟩ => by
            simp only [Option.isNone_iff_eq_none] at hs; simp [hs]⟩
        dsimp only at h1 ⊢
        cases hs : sp.extra.send with
        | none => rw [hs] at h1; simp at h1
        | some sd => simp
      ·
        exfalso
        rename_i _ msg sigs heq _ hph
        rw [← hC] at hc
        simp only [AbstractEphemeralBroadcast.CommitReceiveTransitionOk,
            heq, hph] at hc
        exact hc.2.2.1
    · exfalso
      rename_i x hne
      rw [← hC] at hc
      revert hne hc
      cases EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ dest ctx l) with
      | message msg sigs => intro _ hne; exact hne msg sigs rfl
      | _ => intro hc _; simp
              [AbstractEphemeralBroadcast.CommitReceiveTransitionOk] at hc
  · simp only [hc, ↓reduceIte] at hr
    split_ifs at hr <;> subst hr <;> dsimp only <;>
      exact ⟨fun _ => rfl, fun ⟨h1, h2⟩ => by
        rw [Option.isNone_iff_eq_none] at h2; rw [h2] at h1; simp at h1,
        fun ⟨h, _⟩ => (hc h).elim, fun ⟨h, _⟩ => h⟩

theorem entry_commit_not_retracted_at_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (num : SeqNum)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h1 : EntriesInState st.extra) (h2 : ∀ k : SeqNum, Dafny.IMap.Mem node k)
    (h3 : id < st.nodes.length ∧ st.nodes[id]! = some node) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec
            pcall0) st rtr id
        node
    Dafny.IMap.Mem node1 num ∧
    ((node num).get!.ccert.isSome → (node1 num).get!.ccert =
        (node num).get!.ccert) ∧
    (match st.extra num with
      | some e =>
        (node num).get!.ccert.isNone ∧
            (node1 num).get!.ccert.isSome ∧ e.send.isSome
        → (node1 num).get!.ccert.get!.2 = e.send.get!.1
      | none => True) ∧
    (match st.extra num with
      | some e =>
        (node num).get!.ccert.isNone ∧ e.send.isNone →
            (node1 num).get!.ccert.isNone
      | none => True) := by
  intro rtr node1
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1 num)
  rw [he]
  simp only
  obtain ⟨hm, hor⟩ :=
      sim_node_key_step pcall0 cparams crypto codec st tr qy id node
      num e he (h2 num)
  refine ⟨hm, ?_⟩
  rcases hor with h | ⟨kctx, kl, hkb, h⟩
  · simp only [node1, rtr]
    rw [h]
    refine ⟨fun _ => rfl, fun ⟨h1, h2, _⟩ => ?_, fun ⟨h1, _⟩ => h1⟩
    rw [Option.isNone_iff_eq_none] at h1; rw [h1] at h2; simp at h2
  · simp only [node1, rtr]
    rw [h]
    obtain ⟨ctx, l, htb, -, -⟩ :=
      entryTr_local_shape pcall0 cparams crypto codec st tr qy num
      id kctx kl hkb
    have hsome : st.nodes[id]!.isSome := by rw [h3.2]; rfl
    have hget : st.nodes[id]!.get! = node := by rw [h3.2]; rfl
    obtain ⟨hl, hat⟩ := nodesOverNat_at_q st.nodes num id h3.1 hsome
        (by rw [hget]; exact h2 num)
    rw [hget] at hat
    have hdk : id < (ProofBuilder.nodesOverNat st.nodes num).length ∧
        (ProofBuilder.nodesOverNat st.nodes num)[id]!.isSome :=
          ⟨hl, by rw [hat]; rfl⟩
    have hx := simNext_extra_key_local pcall0 cparams crypto codec st tr qy num
      id ctx l htb e he id kctx kl hkb
    have hIs := entryIntactStep_of pcall0 cparams crypto codec st tr qy num
        hinv hint hhq e he
    have hI := sim_node_key_intact pcall0 cparams crypto codec st tr qy id node
      num hinv hint hhq h3 e he kctx kl hkb
    have hg :=
      eb_nextNodeLocal_ccert (pcall0 (JoinProgram.codecAt codec num)) crypto
      (JoinProgram.codecAt codec num)
      (AbstractEphemeralBroadcast.proxy kctx.unseal_
        (pcall0 (JoinProgram.codecAt codec num)) crypto
          ⟨st.stable, st.delay, st.time, e,
            ProofBuilder.nodesOverNat st.nodes num⟩
        (node num).get!)
      (entryTr pcall0 cparams crypto codec st tr qy num) id kctx kl hkb
      ⟨hI.2.2.1, hI.2.2.2⟩
    obtain ⟨hA, hB, -, hD⟩ := hg
    refine
        ⟨hA, fun ⟨hn, hs, _⟩ => (hB ⟨hs, hn⟩).2.2, fun ⟨hn, hs⟩ => hD ⟨hn, hs⟩⟩

theorem sim_node_key_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum)
    (e : AbstractEphemeralBroadcast.ExtraState P) (he : st.extra key = some e)
    (hm : Dafny.IMap.Mem node key)
    (kctx : EphemeralBroadcastAPI.Context) (kl : EnumeratedNetwork.LocalTransition Nonce)
    (hkb : (entryTr pcall0 cparams crypto codec st tr qy key).base =
        .local_ id kctx kl) :
    (((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
      st (simRtr pcall0 cparams crypto codec st tr qy) id node key).get! =
    AbstractEphemeralBroadcast.nextNodeLocal
      (pcall0 (JoinProgram.codecAt codec key)) crypto
      (JoinProgram.codecAt codec key)
      (AbstractEphemeralBroadcast.proxy kctx.unseal_
        (pcall0 (JoinProgram.codecAt codec key)) crypto
        ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat st.nodes
            key⟩ (node key).get!)
      (entryTr pcall0 cparams crypto codec st tr qy key) := by
  obtain ⟨hmem, hk⟩ :=
      sim_node_key pcall0 cparams crypto codec st tr qy id node key
  have hm1 := hmem.2 ⟨by simp [Dafny.IMap.Mem, he], hm⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.1 hm1
  revert hk
  rw [he, hn, hn']
  simp only [Option.get!_some]
  rw [hkb]
  simp only [AbstractEphemeralBroadcast.nextNode, hkb, ↓reduceIte]
  exact fun h => h

theorem entryTr_message_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (q : Query) (key : SeqNum)
    (dest : Nat) (ctx : EphemeralLogAPI.Context) (created : Time) (src : NodeID)
    (msg : Runtime.Message) (presigs : List (Runtime.Message × Nonce))
    (h : tr.base = .local_ dest ctx (.message created src msg presigs))
    (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome)
    (m : Message M) (hm : codec.dec msg = some m) (hk : m.1 = key) :
    (entryTr pcall0 cparams crypto codec st tr (some q) key).base =
      .local_ dest ((EphemeralLogImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).kctx key)
        (.message created src msg presigs) := by
  rw [entryTr_base_local pcall0 cparams crypto codec st tr (some q) key dest
      ctx _ q h hd rfl]
  unfold JoinNetwork.baseTransitionAt
  simp [hm, hk]

theorem stepNode_ccert_facts {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (num : SeqNum)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (htot : ∀ k, Dafny.IMap.Mem node k)
    (e : AbstractEphemeralBroadcast.ExtraState P) (he : st.extra num = some e)
    (kctx : EphemeralBroadcastAPI.Context) (kl : EnumeratedNetwork.LocalTransition Nonce)
    (hkb : (entryTr pcall0 cparams crypto codec st tr qy num).base =
        .local_ id kctx kl) :
    let n1 := (((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
      codec pcall0) st
      (simRtr pcall0 cparams crypto codec st tr qy) id node num).get!
    let sp := AbstractEphemeralBroadcast.proxy kctx.unseal_
      (pcall0 (JoinProgram.codecAt codec num)) crypto
        ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat st.nodes
          num⟩ (node num).get!
    let crto := AbstractEphemeralBroadcast.CommitReceiveTransitionOk
      (JoinProgram.codecAt codec num)
      kctx.unseal_ (pcall0 (JoinProgram.codecAt codec num))
        sp.xz.csend sp.size e.priv
      (node num).get! id
      (EnumeratedNetwork.transitionEvent crypto
          (entryTr pcall0 cparams crypto codec st tr qy num).base)
    ((node num).get!.ccert.isSome → n1.ccert = (node num).get!.ccert) ∧
    (n1.ccert.isSome ∧ (node num).get!.ccert.isNone →
      crto ∧ e.send.isSome ∧ n1.ccert.get!.2 = e.send.get!.1) ∧
    (crto ∧ e.send.isSome → n1.ccert.isSome) ∧
    ((node num).get!.ccert.isNone ∧ e.send.isNone → n1.ccert.isNone) := by
  intro n1 sp crto
  have hn1 :=
    sim_node_key_local pcall0 cparams crypto codec st tr qy id node num
    e he (htot num) kctx kl hkb
  simp only [n1]
  rw [hn1]
  obtain ⟨ctx, l, htb, -, -⟩ :=
    entryTr_local_shape pcall0 cparams crypto codec st tr qy num id kctx kl hkb
  have hsome : st.nodes[id]!.isSome := by rw [h3.2]; rfl
  have hget : st.nodes[id]!.get! = node := by rw [h3.2]; rfl
  obtain ⟨hl, hat⟩ := nodesOverNat_at_q st.nodes num id h3.1 hsome
      (by rw [hget]; exact htot num)
  rw [hget] at hat
  have hdk : id < (ProofBuilder.nodesOverNat st.nodes num).length ∧
      (ProofBuilder.nodesOverNat st.nodes num)[id]!.isSome :=
        ⟨hl, by rw [hat]; rfl⟩
  have hx := simNext_extra_key_local pcall0 cparams crypto codec st tr qy num
    id ctx l htb e he id kctx kl hkb
  have hIs := entryIntactStep_of pcall0 cparams crypto codec st tr qy num
      hinv hint hhq e he
  have hI := sim_node_key_intact pcall0 cparams crypto codec st tr qy id node
    num hinv hint hhq h3 e he kctx kl hkb
  exact eb_nextNodeLocal_ccert (pcall0 (JoinProgram.codecAt codec num)) crypto
      (JoinProgram.codecAt codec num) sp
      (entryTr pcall0 cparams crypto codec st tr qy num) id kctx kl hkb
      ⟨hI.2.2.1, hI.2.2.2⟩

theorem interpretCommit_some {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (st : State P)
    (u : EphemeralLogAPI.UnsealQ) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature)
    (h : (interpretCommit pcall0 codec u (interpretPrivate st) id msg
        sigs).isSome) :
    ∃ (v : Message M) (e : AbstractEphemeralBroadcast.ExtraState P)
      (cert : ValueCertificate) (val : ViewValue),
      codec.dec msg = some v ∧ st.extra v.1 = some e ∧
      (pcall0 (JoinProgram.codecAt codec v.1)).phase
        (EphemeralBroadcastAPI.checkViewProof u)
        e.priv id msg sigs = .commit cert val ∧
      interpretCommit pcall0 codec u (interpretPrivate st) id msg sigs =
        some (v.1, cert, val) := by
  cases hdm : codec.dec msg with
  | none =>
    unfold interpretCommit at h; simp [hdm] at h
  | some v =>
    cases hev : st.extra v.1 with
    | none =>
      unfold interpretCommit at h; simp [interpretPrivate, hdm, hev] at h
    | some e =>
      rw [interpretCommit_at pcall0 codec st u id msg sigs v hdm e hev] at h ⊢
      revert h
      cases hph : (pcall0 (JoinProgram.codecAt codec v.1)).phase
          (EphemeralBroadcastAPI.checkViewProof u) e.priv id msg sigs with
      | noop => simp
      | commit cert val => intro _; exact ⟨v, e, cert, val, rfl, hev, hph, rfl⟩

theorem step_extra_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (key : SeqNum) (hinv : InvarAt st)
    (hint : EntriesIntact st) (hhq : HonestQuery st tr qy) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (Dafny.IMap.Mem st'.extra key ↔ Dafny.IMap.Mem st.extra key) ∧
    (match st.extra key, st'.extra key with
      | some e, some e' => e'.params = e.params
      | _, _ => True) ∧
    (match st.extra key, st'.extra key with
      | some e, some e' => e.send.isSome → e'.send = e.send
      | _, _ => True) ∧
    (match st.extra key, st'.extra key with
      | some e, some e' =>
        AbstractEphemeralBroadcast.CheckCertificateMonotonic
          (pcall0 (JoinProgram.codecAt codec key)).certx e.priv e'.priv
      | _, _ => True) :=
  step_extra_key_aux pcall0 cparams crypto codec st tr qy key hinv hint hhq

theorem entryValues_kept {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (p : ViewValue × ViewProof)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True))
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    EntryValueAt st.extra p → EntryValueAt st'.extra p :=
  (entryValues_step_aux pcall0 cparams crypto codec st tr qy p hinv
      hint hhq h1 h2).1

theorem entryValues_non_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (p : ViewValue × ViewProof)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True))
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ _ _ _ => True
    | .global _ => EntryValueAt st'.extra p → EntryValueAt st.extra p :=
  (entryValues_step_aux pcall0 cparams crypto codec st tr qy p hinv
      hint hhq h1 h2).2.1

theorem entryValues_new {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (p : ViewValue × ViewProof)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True))
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ _ ctx _ =>
      AbstractEphemeralLog.ValidContextInterrupt ctx ∧
      EntryValueAt st'.extra p ∧ ¬ EntryValueAt st.extra p
      → AbstractEphemeralLog.ValidContextValueAt p ctx.unseal_
    | .global _ => True :=
  (entryValues_step_aux pcall0 cparams crypto codec st tr qy p hinv
      hint hhq h1 h2).2.2

theorem entryValues_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (p : ViewValue × ViewProof)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True))
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (EntryValueAt st.extra p → EntryValueAt st'.extra p) ∧
    (match tr.base with
      | .local_ _ _ _ => True
      | .global _ => EntryValueAt st'.extra p → EntryValueAt st.extra p) ∧
    (match tr.base with
      | .local_ _ ctx _ =>
        AbstractEphemeralLog.ValidContextInterrupt ctx ∧
        EntryValueAt st'.extra p ∧ ¬ EntryValueAt st.extra p
        → AbstractEphemeralLog.ValidContextValueAt p ctx.unseal_
      | .global _ => True) :=
  ⟨entryValues_kept pcall0 cparams crypto codec st tr qy p hinv hint hhq h1 h2,
    entryValues_non_local pcall0 cparams crypto codec st tr qy p hinv
      hint hhq h1 h2,
    entryValues_new pcall0 cparams crypto codec st tr qy p hinv hint hhq h1 h2⟩

theorem node_values_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (p : ViewValue × ViewProof) (h1 : EntriesInState st.extra)
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (NodeValueAt st.nodes p → NodeValueAt st'.nodes p) ∧
    (NodeValueAt st'.nodes p ∧ ¬ NodeValueAt st.nodes p →
      match tr.base with
      | .local_ _ ctx _ =>
          AbstractEphemeralLog.ValidContextValueAt p ctx.unseal_
      | .global _ => False) :=
  node_values_step_aux pcall0 cparams crypto codec st tr qy p h1 h2

theorem node_proofs_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (p : ViewValue × ViewProof)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h1 : EntriesInState st.extra)
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (NodeProofAt st.nodes p → NodeProofAt st'.nodes p) ∧
    (NodeProofAt st'.nodes p ∧ ¬ NodeProofAt st.nodes p →
      match tr.base with
      | .local_ _ _ _ => True
      | .global _ => False) ∧
    (NodeProofAt st'.nodes p ∧ ¬ NodeProofAt st.nodes p →
      match tr.base with
      | .local_ _ ctx _ =>
        AbstractEphemeralLog.ValidContextInterrupt ctx
        → AbstractEphemeralLog.ValidContextValueAt p ctx.unseal_
      | .global _ => True) :=
  node_proofs_step_aux pcall0 cparams crypto codec st tr qy p
      hinv hint hhq h1 h2

theorem setOf_distinct (xs : List SeqNum)
    (h : ∀ i j : Nat, i < xs.length ∧ j < xs.length ∧ i ≠ j → xs[i]! ≠ xs[j]!) :
    (JoinProgram.setOf_ xs).card = xs.length :=
  setOf_distinct_aux xs h

theorem step_entrySend_origin {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True))
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True))
    (h3 : Dafny.IMap.Mem st.extra theEntry)
    (h4 : EntriesInNodes st.nodes)
    (h5 : (entrySend st.extra).isNone) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let params := interpretParams st.extra
    let leader := AbstractEphemeralLog.leader params st.nodes.length
    let leaderok := leader < st.nodes.length ∧ st.nodes[leader]!.isSome
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    ((entrySend st'.extra).isSome →
      match tr.base with
      | .local_ dest ctx l =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
        (((match l with | .interrupt => True | _ => False) ∧
          dest = leader ∧ leaderok ∧
          (match ctx.interrupt () with
            | .send num val proof _ =>
              num = theEntry ∧
              entrySend st'.extra = some (val, some proof)
            | _ => False)) ∨
         ((match l with | .message _ _ _ _ => True | _ => False) ∧ ¬ leaderok ∧
          ¬ ctx.checkTimedOut () ∧
          (match evt with
            | .message msg sigs =>
              let pp := (interpretPrivateCall pcall0 codec).pproof
                ctx.unseal_ (interpretPrivate st) dest msg sigs
              pp.isSome ∧
              (ctx.unseal_ pp.get! ()).isSome ∧
              entrySend st'.extra = some ((ctx.unseal_ pp.get! ()).get!.1, none)
            | _ => False)))
      | .global _ => False) ∧
    (match tr.base with
      | .local_ dest ctx l =>
        (match l with | .interrupt => True | _ => False) ∧
        dest = leader ∧ leaderok ∧
        (match ctx.interrupt () with
          | .send num _ _ _ => num = theEntry
          | _ => False)
        → match ctx.interrupt () with
          | .send _ val proof _ => entrySend st'.extra = some (val, some proof)
          | _ => True
      | .global _ => True) :=
  step_entrySend_origin_aux pcall0 cparams crypto codec st tr qy hinv hint
      hhq h1 h2 h3 h4 h5

theorem step_entry_flags {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query)
    (hlc : LogContextStep codec st tr) (hint : EntriesIntact st)
    (hhq : HonestQuery st tr qy) (h1 : InvarAt st)
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True))
    (h3 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
    let atrabs := interpretTransition pcall0 cparams crypto codec st tr qy
    let atr : AbstractEphemeralLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := atrabs }
    let res :=
        AbstractEphemeralLog.nextExtra ((interpretPrivateCall pcall0) codec)
        crypto codec ast atr
    res.pstable = (interpretExtra codec st').pstable :=
  step_entry_flags_aux pcall0 cparams crypto codec st tr qy hlc h1 hint h2 h3

theorem commit_deadline_idempotent
    (dl0 : Option Time) (wk : Option Time) (stable : Bool) (time : Time)
    (delay : Time) (delivered' : Bool) (pstable : Bool) (pstable' : Bool)
    (dsend : Option ViewValue) (newsend : Bool) :
    let d := AbstractEphemeralBroadcast.nextDeadline dl0 wk stable time delay
      delivered' pstable pstable' dsend newsend
    AbstractEphemeralLog.nextDeadline dl0 d stable time delay delivered'
      pstable' dsend newsend = d :=
  commit_deadline_idempotent_aux dl0 wk stable time delay delivered'
    pstable pstable' dsend newsend

noncomputable def logCommit {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) :
    Option (SeqNum × ValueCertificate × ViewValue) :=
  match tr.base with
  | .local_ dest ctx _ =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match evt with
    | .message msg sigs =>
      (interpretPrivateCall pcall0 codec).commit ctx.unseal_
          (interpretPrivate st) dest msg sigs
    | _ => none
  | .global _ =>
    none

theorem entry_commit_step_at_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) (id : NodeID)
    (node : Node) (num : SeqNum) (h1 : InvarAt st)
    (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (h3 : match tr.base with
      | .local_ dest _ _ => id = dest
      | .global _ => False)
    (h4 : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (h5 : qy.isSome)
    (h6 : (let spec :=
        AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
            (Nonce := Nonce)
      match (generalizing := false) qy with
      | some q =>
        ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
            crypto codec pcall0) st id
            (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | none => False))
 :
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec
            pcall0) st rtr id
        node
    let lc := logCommit pcall0 crypto codec st tr
    Dafny.IMap.Mem node num ∧ Dafny.IMap.Mem node1 num ∧
        Dafny.IMap.Mem st.extra num ∧
    ((node num).get!.ccert.isSome → (node1 num).get!.ccert =
        (node num).get!.ccert) ∧
    ((node num).get!.ccert.isNone ∧ (node1 num).get!.ccert.isSome ↔
      lc.isSome ∧ lc.get!.1 = num) ∧
    ((node num).get!.ccert.isNone ∧ (node1 num).get!.ccert.isSome →
      match st.extra num with
      | some e =>
        e.send.isSome ∧
        (node1 num).get!.ccert.get!.2 = e.send.get!.1 ∧
        lc.get!.2.2 = e.send.get!.1
      | none => False) := by
  intro cparams rtr node1 lc
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h5
  subst hq
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · rw [htb] at h3; exact h3.elim
  rw [htb] at h3
  simp only at h3
  subst h3
  have hsome : st.nodes[id]!.isSome := by rw [h4.2]; rfl
  have hget : st.nodes[id]!.get! = node := by rw [h4.2]; rfl
  have htot : ∀ k, Dafny.IMap.Mem node k := fun k => by
    rw [← hget]; exact h1.2.1 id k ⟨h4.1, hsome⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 num)
  obtain ⟨hm1, hkeep, hval, hnone⟩ :=
    entry_commit_not_retracted_at_aux pcall0 cparams crypto codec st
    tr (some q) id node num h1 hint hhq h1.1 htot h4
  rw [he] at hval hnone
  simp only at hval hnone
  refine ⟨htot num, hm1, h1.1 num, hkeep, ?_⟩
  have hqv := entry_queryValid pcall0 crypto codec aparams st id
    (EnumeratedNetwork.transitionEvent crypto tr.base) q h6 num e he
  obtain ⟨hl, hat⟩ :=
      nodesOverNat_at_q st.nodes num id h4.1 hsome (h1.2.1 id num ⟨h4.1, hsome⟩)
  rw [hget] at hat
  obtain ⟨-, -, hnc, hpca, -⟩ :=
      hqv.2.1 _ (honestNode_iff_get!.2 ⟨hl, by rw [hat]; rfl, rfl⟩)
  have hnc' := hnc
    (((AbstractEphemeralBroadcast.noneRetiredNodes_iff _).1
      (entry_intact_of st num h1 hint e)) id ⟨hl, by rw [hat]; rfl⟩)
  have hpca' := hpca
  simp only [hat, Option.get!_some] at hnc' hpca'
  have hfresh : (node num).get!.ccert.isNone ∧ (node1 num).get!.ccert.isSome →
      ∃ cert val, lc = some (num, cert, val) ∧ e.send.isSome ∧
        (node1 num).get!.ccert.get!.2 = e.send.get!.1 ∧
          val = e.send.get!.1 := by
    rintro ⟨hn, hs⟩
    obtain ⟨-, hor⟩ :=
      sim_node_key_step pcall0 cparams crypto codec st tr (some q)
      id node num e he (htot num)
    rcases hor with h | ⟨kctx, kl, hkb, -⟩
    · exfalso
      simp only [node1, rtr] at hs; rw [h] at hs
      rw [Option.isNone_iff_eq_none] at hn; rw [hn] at hs; simp at hs
    · obtain ⟨-, hB, -, -⟩ :=
        stepNode_ccert_facts pcall0 cparams crypto codec st tr (some q) id node
        num h1 hint hhq h4 htot e he kctx kl hkb
      obtain ⟨hcrto, hsend, hv⟩ := hB ⟨hs, hn⟩
      obtain ⟨ctx', l', htb', hu, -⟩ :=
        entryTr_unseal pcall0 cparams crypto codec st tr (some q)
        num id kctx kl hkb ⟨h4.1, hsome⟩ (by rw [htb]; rfl)
      rw [htb] at htb'
      simp only [EnumeratedNetwork.Transition.local_.injEq] at htb'
      obtain ⟨-, hc', hl'⟩ := htb'
      subst hc' hl'
      obtain ⟨ctx2, l2, htb2, -, hmsgk⟩ :=
        entryTr_local_shape pcall0 cparams crypto codec st tr
        (some q) num id kctx kl hkb
      cases kl with
      | message created src m presigs =>
        obtain ⟨hl, hdec⟩ := hmsgk created src m presigs rfl
        rw [htb] at htb2
        simp only [EnumeratedNetwork.Transition.local_.injEq] at htb2
        obtain ⟨-, -, hl2⟩ := htb2
        subst hl2
        subst hl
        revert hdec
        cases hdm : codec.dec m with
        | none => intro h; exact h.elim
        | some v =>
          intro hv1
          simp only at hv1
          have hcrto0 := hcrto
          rw [hkb] at hcrto0
          simp only [EnumeratedNetwork.transitionEvent] at hcrto0
          rw [hu] at hcrto0
          rw [hkb] at hcrto
          simp only [EnumeratedNetwork.transitionEvent,
            AbstractEphemeralBroadcast.CommitReceiveTransitionOk, hu] at hcrto
          obtain ⟨-, hcs, hphc, hphv, -, -⟩ := hcrto
          have hlc : lc = interpretCommit pcall0 codec ctx.unseal_
              (interpretPrivate st) id m
              (EnumeratedNetwork.signMessages crypto presigs src) := by
            simp only [lc, logCommit, htb]; rfl
          have hv0 : st.extra v.1 = some e := by rw [hv1]; exact he
          rw [interpretCommit_at pcall0 codec st ctx.unseal_ id m _ v hdm e hv0]
              at hlc
          revert hphc hphv hlc
          rw [hv1]
          cases hph : (pcall0 (JoinProgram.codecAt codec num)).phase
              (EphemeralBroadcastAPI.checkViewProof ctx.unseal_) e.priv id m
              (EnumeratedNetwork.signMessages crypto presigs src) with
          | commit cert val =>
            intro _ hphv hlc
            refine ⟨cert, val, hlc, hsend, hv, ?_⟩
            have hk := hnc' ctx.unseal_
            simp only [AbstractEphemeralBroadcast.NowCommitOkAt] at hk
            have hevk : JoinProgram.eventFor num codec.dec
                (EnumeratedNetwork.transitionEvent crypto tr.base) =
                .message m (EnumeratedNetwork.signMessages crypto presigs src) := by
              rw [htb]; simp
                  [EnumeratedNetwork.transitionEvent, JoinProgram.eventFor, hdm, hv1]
            rw [hevk] at hk
            obtain ⟨hk1, hk2⟩ := hk
            have hcr : AbstractEphemeralBroadcast.CommitReceiveTransitionOk
                (JoinProgram.codecAt codec num) ctx.unseal_
                  (pcall0 (JoinProgram.codecAt codec num))
                (AbstractEphemeralBroadcast.proxy ctx.unseal_
                  (pcall0 (JoinProgram.codecAt codec num)) crypto
                    ⟨st.stable, st.delay, st.time, e,
                      ProofBuilder.nodesOverNat st.nodes num⟩
                  (node num).get!).xz.csend
                (AbstractEphemeralBroadcast.proxy ctx.unseal_
                  (pcall0 (JoinProgram.codecAt codec num)) crypto
                    ⟨st.stable, st.delay, st.time, e,
                      ProofBuilder.nodesOverNat st.nodes num⟩
                  (node num).get!).size e.priv (node num).get! id
                (.message m (EnumeratedNetwork.signMessages crypto presigs src)) := hcrto0
            obtain ⟨-, hcsend, -, hsv⟩ := hk2 (hk1.2 hcr)
            rw [hphv, ← hcsend, hsv]
            rfl
          | noop => intro h; exact h.elim
      | _ =>
        exfalso
        rw [hkb] at hcrto
        simp [EnumeratedNetwork.transitionEvent,
              AbstractEphemeralBroadcast.CommitReceiveTransitionOk] at hcrto
  refine ⟨⟨fun hf => ?_, fun ⟨hls, hl1⟩ => ?_⟩, fun hf => ?_⟩
  · obtain ⟨cert, val, hlc, -⟩ := hfresh hf
    rw [hlc]; simp
  ·
    have hlc : lc = match EnumeratedNetwork.transitionEvent crypto tr.base with
        | .message msg sigs =>
          interpretCommit pcall0 codec ctx.unseal_
              (interpretPrivate st) id msg sigs
        | _ => none := by
      simp only [lc, logCommit, htb]; rfl
    rw [htb] at hlc
    cases l with
    | message created src m presigs =>
      simp only [EnumeratedNetwork.transitionEvent] at hlc
      rw [hlc] at hls hl1
      obtain ⟨v, ev, cert, val, hdm, hev, hph, hic⟩ :=
        interpretCommit_some pcall0 codec st ctx.unseal_ id m _ hls
      rw [hic] at hl1
      simp only [Option.get!_some] at hl1
      subst hl1
      rw [he] at hev
      obtain rfl := Option.some.inj hev
      have hkb := entryTr_message_at pcall0 cparams crypto codec st tr q v.1 id
        ctx created src m presigs htb ⟨h4.1, hsome⟩ v hdm rfl
      have hevk : JoinProgram.eventFor v.1 codec.dec
          (EnumeratedNetwork.transitionEvent crypto tr.base) =
          .message m (EnumeratedNetwork.signMessages crypto presigs src) := by
        rw [htb]; simp [EnumeratedNetwork.transitionEvent, JoinProgram.eventFor, hdm]
      have hp := hpca' ctx.unseal_
      rw [hevk] at hp
      simp only [hph] at hp
      have hcr := hp trivial
      have hk := hnc' ctx.unseal_
      simp only [AbstractEphemeralBroadcast.NowCommitOkAt] at hk
      rw [hevk] at hk
      obtain ⟨hk1, hk2⟩ := hk
      obtain ⟨-, -, hsend, -⟩ := hk2 (hk1.2 hcr)
      have hn : (node v.1).get!.ccert.isNone := by
        simp only [AbstractEphemeralBroadcast.CommitReceiveTransitionOk] at hcr
        exact hcr.2.2.2.2.2
      refine ⟨hn, ?_⟩
      obtain ⟨-, -, hC, -⟩ :=
        stepNode_ccert_facts pcall0 cparams crypto codec st tr (some q) id
        node v.1 h1 hint hhq h4 htot _ he _ _ hkb
      apply hC
      refine ⟨?_, hsend⟩
      rw [hkb]
      exact hcr
    | _ => rw [hlc] at hls; simp [EnumeratedNetwork.transitionEvent] at hls
  · obtain ⟨cert, val, hlc, hsend, hv, hval⟩ := hfresh hf
    rw [he]
    refine ⟨hsend, hv, ?_⟩
    rw [hlc]; exact hval

theorem commit_readings_step_aux {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) (id : NodeID)
    (node : Node) (h1 : InvarAt st) (hint : EntriesIntact st)
    (hhq : HonestQuery st tr qy)
    (h3 : match tr.base with
      | .local_ dest _ _ => id = dest
      | .global _ => False)
    (h4 : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (h5 : qy.isSome)
    (h6 : (let spec :=
        AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
            (Nonce := Nonce)
      match (generalizing := false) qy with
      | some q =>
        ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
            crypto codec pcall0) st id
            (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | none => False))
    (h8 :
      (let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
      match tr.base with
      | .local_ _ ctx _ => AbstractEphemeralLog.ValidContextExtra
          ast.extra ctx.unseal_
      | .global _ => False)) :
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec
            pcall0) st rtr id
        node
    let lc := logCommit pcall0 crypto codec st tr
    let osend := entrySend st.extra
    (interpretNodeAt node1).ccert =
      (if (interpretNodeAt node).ccert.isSome then (interpretNodeAt node).ccert
       else if lc.isSome ∧ lc.get!.1 = theEntry ∧ osend.isSome ∧
                                                    lc.get!.2.2 = osend.get!.1
       then some osend.get!.1
       else none) ∧
    (interpretNodeAt node1).vcommit =
      (if lc.isSome ∧ lc.get!.2.2.isSome ∧
          ((interpretNodeAt node).vcommit.isNone ∨
            lc.get!.1 < (interpretNodeAt node).ventry.get!)
       then some lc.get!.2.2 else (interpretNodeAt node).vcommit) ∧
    (interpretNodeAt node1).ventry =
      (if lc.isSome ∧ lc.get!.2.2.isSome ∧
          ((interpretNodeAt node).vcommit.isNone ∨
            lc.get!.1 < (interpretNodeAt node).ventry.get!)
       then some lc.get!.1 else (interpretNodeAt node).ventry) := by
  intro cparams rtr node1 lc osend
  have E : ∀ num, Dafny.IMap.Mem node num ∧ Dafny.IMap.Mem node1 num ∧
      Dafny.IMap.Mem st.extra num ∧
      ((node num).get!.ccert.isSome → (node1 num).get!.ccert =
          (node num).get!.ccert) ∧
      ((node num).get!.ccert.isNone ∧ (node1 num).get!.ccert.isSome ↔
        lc.isSome ∧ lc.get!.1 = num) ∧
      ((node num).get!.ccert.isNone ∧ (node1 num).get!.ccert.isSome →
        match st.extra num with
        | some e =>
          e.send.isSome ∧
          (node1 num).get!.ccert.get!.2 = e.send.get!.1 ∧
          lc.get!.2.2 = e.send.get!.1
        | none => False) := fun num =>
    entry_commit_step_at_aux pcall0 crypto codec aparams st tr qy id node num h1
        hint hhq h3 h4 h5 h6
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hm0, hm10, -, hkeep, hiff, hval⟩ := E theEntry
    obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (h1.1 theEntry)
    have hos : osend = e0.send := by simp only [osend, entrySend, he0]
    have hic : ∀ n : Node, Dafny.IMap.Mem n theEntry →
        (interpretNodeAt n).ccert =
        if (n theEntry).get!.ccert.isSome then
          some (n theEntry).get!.ccert.get!.2 else none := by
      intro n hn
      simp only [interpretNodeAt, hn, true_and]
    rw [hic node1 hm10, hic node hm0]
    by_cases hs : (node theEntry).get!.ccert.isSome
    · rw [hkeep hs]
      simp [hs]
    · have hn : (node theEntry).get!.ccert.isNone := by simpa using hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
      by_cases hs1 : (node1 theEntry).get!.ccert.isSome
      · have hv := hval ⟨hn, hs1⟩
        rw [he0] at hv
        obtain ⟨hsend, hv1, hv2⟩ := hv
        obtain ⟨hl1, hl2⟩ := hiff.1 ⟨hn, hs1⟩
        rw [hos]
        simp only [hs1, ↓reduceIte, hl1, hl2, hsend, hv2, and_self]
        rw [hv1]
      · simp only [hs1, Bool.false_eq_true, ↓reduceIte]
        have hnc :
            ¬ (lc.isSome = true ∧ lc.get!.1 = theEntry ∧ osend.isSome = true ∧
            lc.get!.2.2 = osend.get!.1) := by
          rintro ⟨hl1, hl2, -⟩
          exact hs1 (hiff.2 ⟨hl1, hl2⟩).2
        simp only [hnc, ↓reduceIte]
  ·
    show valueCommit node1 = _ ∧ valueCommitEntry node1 = _
    have hvn : (valueCommit node).isNone = (valueCommitEntry node).isNone :=
      valueCommit_isNone node
    have hstay : ∀ num, ¬ (lc.isSome = true ∧ lc.get!.1 = num) →
        (node1 num).get!.ccert = (node num).get!.ccert := by
      intro num hnl
      obtain ⟨-, -, -, hkeep, hiff, -⟩ := E num
      by_cases hs : (node num).get!.ccert.isSome
      · exact hkeep hs
      · have hn : (node num).get!.ccert.isNone := by simpa using hs
        have hn1 : (node1 num).get!.ccert.isNone := by
          by_contra hc
          refine hnl (hiff.1 ⟨hn, ?_⟩)
          revert hc
          cases (node1 num).get!.ccert <;> simp
        rw [Option.isNone_iff_eq_none] at hn hn1
        rw [hn, hn1]
    have hhas : ∀ num, ¬ (lc.isSome = true ∧ lc.get!.1 = num) →
        (HasValueCommitAt node1 num ↔ HasValueCommitAt node num) := by
      intro num hnl
      obtain ⟨hm, hm1, -⟩ := E num
      simp only [HasValueCommitAt, hstay num hnl]
      exact ⟨fun ⟨_, a, b⟩ => ⟨hm, a, b⟩, fun ⟨_, a, b⟩ => ⟨hm1, a, b⟩⟩
    by_cases hl : lc.isSome = true
    ·
      obtain ⟨hmk, hm1k, -, -, hiffk, hvalk⟩ := E lc.get!.1
      have hfk := hiffk.2 ⟨hl, rfl⟩
      have hvk := hvalk hfk
      obtain ⟨ek, hek⟩ := Option.isSome_iff_exists.1 (h1.1 lc.get!.1)
      rw [hek] at hvk
      obtain ⟨-, hv1k, hv2k⟩ := hvk
      have key := valueCommit_fresh node node1 lc.get!.1 lc.get!.2.2
        (fun num hne => hhas num (fun ⟨_, h⟩ => hne h.symm))
        (fun num hne _ => by rw [hstay num (fun ⟨_, h⟩ => hne h.symm)])
        (fun ⟨_, h, _⟩ => by
          have := hfk.1
          rw [Option.isNone_iff_eq_none] at this
          rw [this] at h; exact absurd h (by simp))
        ⟨fun ⟨_, _, h⟩ => by rw [hv1k, ← hv2k] at h; exact h,
          fun h => ⟨hm1k, hfk.2, by rw [hv1k, ← hv2k]; exact h⟩⟩
        (fun _ => by rw [hv1k, ← hv2k])
      simp only at key
      have hvi : (interpretNodeAt node).vcommit = valueCommit node := rfl
      have hei : (interpretNodeAt node).ventry = valueCommitEntry node := rfl
      rw [hvi, hei, hvn]
      simp only [hl, true_and]
      exact ⟨key.2, key.1⟩
    ·
      have hno : ¬ (lc.isSome = true ∧ lc.get!.2.2.isSome = true ∧
          ((interpretNodeAt node).vcommit.isNone = true ∨
            lc.get!.1 < (interpretNodeAt node).ventry.get!)) :=
        fun ⟨h, _⟩ => hl h
      rw [ite_eq_right hno, ite_eq_right hno]
      have hiff : ∀ num, HasValueCommitAt node num ↔
          HasValueCommitAt node1 num :=
        fun num => (hhas num (fun ⟨h, _⟩ => hl h)).symm
      refine ⟨valueCommit_same node node1 hiff
        (fun num _ => by rw [hstay num (fun ⟨h, _⟩ => hl h)]),
        valueCommitEntry_same node node1 hiff⟩

theorem logNode_commit_readings {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (atrabs : AbstractEphemeralLog.ExtraTransition (Private P))
    (anode : AbstractEphemeralLog.Node)
    (dest : Nat) (ctx : EphemeralLogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (htb : tr.base = .local_ dest ctx l) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let atr : AbstractEphemeralLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := atrabs }
    let res :=
      AbstractEphemeralLog.nextNodeLocal ((interpretPrivateCall pcall0) codec)
      crypto codec ast atr dest anode
    let lc := logCommit pcall0 crypto codec st tr
    let osend := entrySend st.extra
    res.ccert =
      (if anode.ccert.isSome then anode.ccert
       else if lc.isSome ∧ lc.get!.1 = theEntry ∧ osend.isSome ∧
                                   lc.get!.2.2 = osend.get!.1
       then some osend.get!.1
       else none) ∧
    res.vcommit =
      (if lc.isSome ∧ lc.get!.2.2.isSome ∧
          (anode.vcommit.isNone ∨ lc.get!.1 < anode.ventry.get!)
       then some lc.get!.2.2 else anode.vcommit) ∧
    res.ventry =
      (if lc.isSome ∧ lc.get!.2.2.isSome ∧
          (anode.vcommit.isNone ∨ lc.get!.1 < anode.ventry.get!)
       then some lc.get!.1 else anode.ventry) := by
  intro ast atr res lc osend
  have hab : atr.base = .local_ dest ctx l := htb
  simp only [res, AbstractEphemeralLog.nextNodeLocal, hab]
  have hpriv : ast.extra.priv = interpretPrivate st := rfl
  have hsend : ast.extra.send = osend := rfl
  have hsentry :
      ast.extra.sentry = if osend.isSome then some theEntry else none := rfl
  simp only [lc, logCommit, htb, hpriv, hsend]
  generalize EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l) = evt
  cases evt with
  | message msg sigs =>
    simp only [AbstractEphemeralLog.CommitReceiveTransitionOk,
      AbstractEphemeralLog.nextValueCommit, hpriv, hsend, hsentry]
    refine ⟨?_, by split_ifs <;> rfl, by split_ifs <;> rfl⟩
    by_cases ha : anode.ccert.isSome
    · simp [ha]
    · simp only [ha]
      by_cases hs : osend.isSome
      · simp only [hs, ↓reduceIte, Option.get!_some, true_and,
            Option.isSome_some]
      · simp [hs]
  | _ =>
    simp [AbstractEphemeralLog.CommitReceiveTransitionOk,
      AbstractEphemeralLog.nextValueCommit]

theorem list_get_elem_bang_set {α : Type} [Inhabited α] (l : List α)
    (i j : Nat) (v : α)
    (hi : i < l.length) : (l.set j v)[i]! = if i = j then v else l[i]! := by
  have hi' : i < (l.set j v).length := by simpa using hi
  rw [getElem!_pos _ i hi', getElem!_pos l i hi, List.getElem_set]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun e => h e.symm
    simp [h, h']

theorem interpret_ccert_is_some (node : Node)
    (hm : Dafny.IMap.Mem node theEntry) : (interpretNodeAt node).ccert.isSome =
      (node theEntry).get!.ccert.isSome := by
  simp only [interpretNodeAt]
  by_cases h : (node theEntry).get!.ccert.isSome <;> simp [hm, h]

theorem all_committed_agree (A : List (Option AbstractEphemeralLog.Node))
    (B : List (Option AbstractEphemeralBroadcast.Node))
    (hl : A.length = B.length)
    (hs : ∀ i : Nat, i < A.length → A[i]!.isSome = B[i]!.isSome)
    (hc : ∀ i : Nat, i < A.length → A[i]!.isSome →
      A[i]!.get!.ccert.isSome = B[i]!.get!.ccert.isSome) :
    AbstractEphemeralLog.AllNodesCommitted A ↔
      AbstractEphemeralBroadcast.AllDelivered B := by
  rw [AbstractEphemeralLog.allNodesCommitted_iff,
      AbstractEphemeralBroadcast.allDelivered_iff]
  constructor
  · intro h i ⟨hi, his⟩
    have hia : i < A.length := hl ▸ hi
    have hsa : A[i]!.isSome := (hs i hia) ▸ his
    rw [← hc i hia hsa]
    exact h i ⟨hia, hsa⟩
  · intro h i ⟨hi, his⟩
    rw [hc i hi his]
    exact h i ⟨hl ▸ hi, (hs i hi) ▸ his⟩

theorem entry_delivered_agrees {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) (hhq : HonestQuery st tr qy)
    (hint : EntriesIntact st) (h1 : InvarAt st)
    (h2 : Dafny.IMap.Mem st.extra theEntry)
    (h3 : cparams = ProofBuilder.mapParams Function_.identity aparams)
    (h4 : (match tr.base with
      | .local_ _ _ _ => True
      | .global _ => False))
    (h5 : qy.isSome)
    (h6 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => False))
    (h7 : AbstractEphemeralLog.EntryStepped (interpretPrivateCall pcall0 codec)
      (interpretExtra codec st) tr.base)
    (h8 : (match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
            st dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False))
    (h10 : let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st
      match tr.base with
      | .local_ _ ctx _ =>
        AbstractEphemeralLog.ValidContextNodes ast.nodes ctx.unseal_ ∧
        AbstractEphemeralLog.ValidContextExtra ast.extra ctx.unseal_
      | .global _ => False) :
    let key := theEntry
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
    let atrabs := interpretTransition pcall0 cparams crypto codec st tr qy
    let atr : AbstractEphemeralLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := atrabs }
    let trk := entryTr pcall0 cparams crypto codec st tr qy key
    let codeck := JoinProgram.codecAt codec key
    let stk := entrySt st key h2
    (match tr.base with
      | .local_ dest _ _ =>
        match trk.base with
        | .local_ kdest _ _ => kdest = dest
        | .global _ => False
      | .global _ => True) ∧
    (AbstractEphemeralLog.DeliveredAfter ((interpretPrivateCall pcall0) codec)
      crypto codec ast atr ↔ AbstractEphemeralBroadcast.AllDelivered
        (AbstractEphemeralBroadcast.nextNodes (pcall0 codeck) crypto codeck
            stk trk)) := by
  intro key ast atrabs atr trk codeck stk
  subst h3
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h5
  subst hq
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · rw [htb] at h4; exact h4.elim
  have h6' := h6
  rw [htb] at h6'
  obtain ⟨hdl, hds⟩ := h6'
  obtain ⟨node, hnode⟩ := Option.isSome_iff_exists.1 hds
  have hz := entry_zero_stepped_aux pcall0
    (ProofBuilder.mapParams Function_.identity aparams) crypto
    codec st tr (some q) (by rw [htb]; exact ⟨hdl, hds⟩) rfl
  simp only at hz
  obtain ⟨hstep, hloc, -⟩ := hz
  have hkl := hstep.1 h7
  rcases hkb : trk.base with g | ⟨kdest, kctx, kl⟩
  · have hkb' :
        (entryTr pcall0 (ProofBuilder.mapParams Function_.identity aparams)
        crypto codec st tr (some q) theEntry).base = .global g := hkb
    rw [hkb'] at hkl; exact hkl.elim
  have hkb' :
      (entryTr pcall0 (ProofBuilder.mapParams Function_.identity aparams)
      crypto codec st tr (some q) theEntry).base = .local_ kdest kctx kl := hkb
  rw [hkb', htb] at hloc
  obtain ⟨hkd, -, -, -⟩ := hloc
  subst hkd
  refine ⟨rfl, ?_⟩
  have hnd : st.nodes[kdest]!.get! = node := by rw [hnode]; rfl
  have hin : EntriesInNodes st.nodes := h1.2.1
  have hm : Dafny.IMap.Mem node theEntry := by
    have := hin kdest theEntry ⟨hdl, hds⟩; rwa [hnd] at this
  have hastn :
      ast.nodes = ProofBuilder.semiInterpretNodes interpretNode codec st := rfl
  obtain ⟨hal, hat⟩ := semiInterpretNodes_at codec st kdest hdl hds
  rw [hnd] at hat
  have hab : atr.base = .local_ kdest ctx l := htb
  simp only [AbstractEphemeralLog.deliveredAfter_old, hab]
  rw [hastn, ite_eq_left ⟨hal, by rw [hat]; rfl⟩, hat, Option.get!_some]
  have hstkn : stk.nodes = ProofBuilder.nodesOverNat st.nodes theEntry := rfl
  obtain ⟨hkl', hkat⟩ :=
      nodesOverNat_at st.nodes theEntry kdest hdl hds (by rw [hnd]; exact hm)
  rw [hnd] at hkat
  simp only [AbstractEphemeralBroadcast.nextNodes_old, hkb]
  rw [hstkn, ite_eq_left ⟨hkl', by rw [hkat]; rfl⟩, hkat, Option.get!_some]
  have h10' := h10
  simp only [htb] at h10'
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  let node1 :=
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
    st (simRtr pcall0 cparams crypto codec st tr (some q)) kdest node
  have he := Dafny.IMap.get_eq st.extra theEntry h2
  have hn1 : (node1 theEntry).get! =
      AbstractEphemeralBroadcast.nextNodeLocal (pcall0 codeck) crypto codeck
        (AbstractEphemeralBroadcast.proxy kctx.unseal_
          (pcall0 codeck) crypto stk (node theEntry).get!) trk :=
    sim_node_key_local pcall0 cparams crypto codec st tr (some q) kdest node
      theEntry _ he hm kctx kl hkb'
  have hm1 : Dafny.IMap.Mem node1 theEntry :=
    (sim_node_key pcall0 cparams crypto codec st tr (some q) kdest node
        theEntry).1.2 ⟨h2, hm⟩
  have hcr :=
    (commit_readings_step_aux pcall0 crypto codec aparams st tr (some q)
    kdest node h1 hint (honestQuery_some st tr q)
    (by rw [htb]) ⟨hdl, hnode⟩ rfl (by simp only; rw [htb] at h8 ⊢; exact h8)
    (by simp only [htb]; exact h10'.2)).1
  have hlr := (logNode_commit_readings pcall0 crypto codec st tr atrabs
    (interpretNodeAt node) kdest ctx l htb).1
  have hkey :
      (AbstractEphemeralLog.nextNodeLocal ((interpretPrivateCall pcall0) codec)
      crypto codec ast atr kdest (interpretNodeAt node)).ccert.isSome =
      (AbstractEphemeralBroadcast.nextNodeLocal (pcall0 codeck) crypto codeck
        (AbstractEphemeralBroadcast.proxy kctx.unseal_
          (pcall0 codeck) crypto stk
          (node theEntry).get!) trk).ccert.isSome := by
    rw [← hn1, ← interpret_ccert_is_some node1 hm1]
    exact congrArg Option.isSome (hlr.trans hcr.symm)
  have hl1 : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := ProofBuilder.semiInterpretNodes_spec _ _ _
  have hl2 : (ProofBuilder.nodesOverNat st.nodes theEntry).length =
      st.nodes.length := (ProofBuilder.nodesOverNat_spec _ _).symm
  apply all_committed_agree
  · simp only [List.length_set, hl1, hl2]
  · intro i hi
    simp only [List.length_set, hl1] at hi
    rw [list_get_elem_bang_set _ _ _ _ (by rw [hl1]; exact hi),
      list_get_elem_bang_set _ _ _ _ (by rw [hl2]; exact hi)]
    split_ifs
    · rfl
    · rw [semi_interpret_is_some, nodesOverNat_is_some st.nodes theEntry hin]
  · intro i hi his
    simp only [List.length_set, hl1] at hi
    rw [list_get_elem_bang_set _ _ _ _ (by rw [hl1]; exact hi)] at his ⊢
    rw [list_get_elem_bang_set _ _ _ _ (by rw [hl2]; exact hi)]
    split_ifs with hik
    · simpa only [Option.get!_some] using hkey
    · simp only [hik, ↓reduceIte] at his
      rw [semi_interpret_is_some] at his
      have hmi : Dafny.IMap.Mem st.nodes[i]!.get! theEntry :=
          hin i theEntry ⟨hi, his⟩
      rw [(semiInterpretNodes_at codec st i hi his).2,
        (nodesOverNat_at st.nodes theEntry i hi his hmi).2]
      simp only [Option.get!_some]
      exact interpret_ccert_is_some _ hmi

theorem entryDeadline_inputs_agree {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) (hint : EntriesIntact st)
    (hhq : HonestQuery st tr qy) (h1 : InvarAt st)
    (h2 : cparams = ProofBuilder.mapParams Function_.identity aparams)
    (h3 : (match tr.base with
      | .local_ _ _ _ => True
      | .global _ => False))
    (h4 : qy.isSome)
    (h5 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => False))
    (h6 : Dafny.IMap.Mem st.extra theEntry)
    (h7 : match tr.base with
      | .local_ dest _ _ => Dafny.IMap.Mem st.nodes[dest]!.get! theEntry
      | .global _ => False)
    (h8 : (match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
            st dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False))
    (h9 : AbstractEphemeralLog.EntryStepped (interpretPrivateCall pcall0 codec)
      (interpretExtra codec st) tr.base) :
    let key := theEntry
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let extra1 := ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto
            codec pcall0) st rtr
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
    let atrabs := interpretTransition pcall0 cparams crypto codec st tr qy
    let atr : AbstractEphemeralLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := atrabs }
    let trk := entryTr pcall0 cparams crypto codec st tr qy key
    let codeck := JoinProgram.codecAt codec key
    let stk := entrySt st key h6
    let pcallk := pcall0 codeck
    match tr.base with
    | .local_ dest ctx _ =>
      match trk.base with
      | .local_ kdest kctx _ =>
        kdest = dest ∧
        kctx.unseal_ = ctx.unseal_ ∧
        (let sp := AbstractEphemeralBroadcast.proxy kctx.unseal_
           pcallk crypto stk (st.nodes[dest]!.get! key).get!
         let nodesk' :=
           AbstractEphemeralBroadcast.nextNodes pcallk crypto codeck stk trk
         let xz' := AbstractEphemeralBroadcast.summarize nodesk' kctx.unseal_
         st'.extra = extra1 ∧
         (∃ h : Dafny.IMap.Mem extra1 key, Dafny.IMap.get extra1 key h =
             AbstractEphemeralBroadcast.nextExtra pcallk crypto
               codeck sp xz' trk) ∧
         sp.extra.send = ast.extra.send ∧
         sp.extra.deadline = ast.extra.deadline ∧
         sp.extra.pstable = ast.extra.pstable ∧
         AbstractEphemeralLog.deliverySend ast = (if sp.leaderok
              then (if sp.extra.send.isSome ∧ sp.extra.send.get!.2.isSome
                    then some sp.extra.send.get!.1 else none)
              else none) ∧
         (AbstractEphemeralBroadcast.HonestSendTransitionOk sp trk ↔
           AbstractEphemeralLog.HonestSendTransitionOk ast atr))
      | .global _ => False
    | .global _ => True := by
  intro key rtr st' extra1 ast atrabs atr trk codeck stk pcallk
  subst h2
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h4
  subst hq
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · rw [htb] at h3; exact h3.elim
  have h5' := h5
  rw [htb] at h5'
  obtain ⟨hdl, hds⟩ := h5'
  have hz := entry_zero_stepped_aux pcall0
    (ProofBuilder.mapParams Function_.identity aparams) crypto
    codec st tr (some q) (by rw [htb]; exact ⟨hdl, hds⟩) rfl
  simp only at hz
  obtain ⟨hstep, hloc, -⟩ := hz
  have hkl := hstep.1 h9
  rcases hkb : trk.base with g | ⟨kdest, kctx, kl⟩
  · have hkb' :
        (entryTr pcall0 (ProofBuilder.mapParams Function_.identity aparams)
        crypto codec st tr (some q) theEntry).base = .global g := hkb
    rw [hkb'] at hkl; exact hkl.elim
  have hkb' :
      (entryTr pcall0 (ProofBuilder.mapParams Function_.identity aparams)
      crypto codec st tr (some q) theEntry).base = .local_ kdest kctx kl := hkb
  rw [hkb', htb] at hloc
  obtain ⟨hkd, hku, hkto, hkint⟩ := hloc
  subst hkd
  dsimp only
  refine ⟨rfl, hku, ?_⟩
  have he0 := Dafny.IMap.get_eq st.extra theEntry h6
  set e0 := Dafny.IMap.get st.extra theEntry h6 with he0def
  have hin : EntriesInNodes st.nodes := h1.2.1
  have hm : Dafny.IMap.Mem st.nodes[kdest]!.get! theEntry :=
      hin kdest theEntry ⟨hdl, hds⟩
  obtain ⟨hkl', hkat⟩ := nodesOverNat_at st.nodes theEntry kdest hdl hds hm
  have hstkn : stk.nodes = ProofBuilder.nodesOverNat st.nodes theEntry := rfl
  have hstke : stk.extra = e0 := rfl
  have hx : st'.extra = extra1 := by
    have hshape := (next_shape
      (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra'
          crypto codec pcall0)
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
      st rtr).2
    obtain ⟨c, hc, -⟩ :=
      simRtr_local pcall0 (ProofBuilder.mapParams Function_.identity aparams)
      crypto codec st tr (some q) kdest ctx l htb
    have hc' : rtr.base = .local_ kdest c l := hc
    rw [hc'] at hshape
    exact hshape.1
  have hk := simNext_extra_key_local pcall0
    (ProofBuilder.mapParams Function_.identity aparams) crypto
    codec st tr (some q) theEntry kdest ctx l htb e0 he0 kdest kctx kl hkb'
  have hk' : extra1 key =
      some (AbstractEphemeralBroadcast.nextExtra pcallk crypto codeck
      (AbstractEphemeralBroadcast.proxy kctx.unseal_ pcallk crypto stk
        (st.nodes[kdest]!.get! key).get!)
      (AbstractEphemeralBroadcast.summarize
        (AbstractEphemeralBroadcast.nextNodes pcallk crypto codeck stk trk)
          kctx.unseal_) trk) := by
    rw [← hx]
    refine hk.trans ?_
    congr 1
    rw [AbstractEphemeralBroadcast.nextBase_old]
    have hkb2 :
        (entryTr pcall0 (ProofBuilder.mapParams Function_.identity aparams)
        crypto codec st
        tr (some q) theEntry).base = .local_ kdest kctx kl := hkb'
    simp only [hkb2]
    have hd : kdest < (ProofBuilder.nodesOverNat st.nodes theEntry).length ∧
        (ProofBuilder.nodesOverNat st.nodes theEntry)[kdest]!.isSome :=
          ⟨hkl', by rw [hkat]; rfl⟩
    simp only [hd, hkat, Option.get!_some]
    rfl
  have hmx : Dafny.IMap.Mem extra1 key := by simp [Dafny.IMap.Mem, hk']
  have hsend : (interpretExtra codec st).send = e0.send := by
    simp only [interpretExtra, entrySend, he0]
  have hlen1 : (ProofBuilder.nodesOverNat st.nodes theEntry).length =
      st.nodes.length := (ProofBuilder.nodesOverNat_spec _ _).symm
  have hlen2 : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := ProofBuilder.semiInterpretNodes_spec _ _ _
  have hlok : (AbstractEphemeralBroadcast.proxy kctx.unseal_ pcallk crypto stk
      (st.nodes[kdest]!.get! key).get!).leaderok =
        decide (AbstractEphemeralLog.LeaderOk ast) :=
    leaderOk_agree codec st hin (entry_intact_at_aux st theEntry h1 hint).2 e0
      he0 kctx.unseal_ pcallk crypto (st.nodes[kdest]!.get! key).get!
  refine ⟨hx, ⟨hmx, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := Dafny.IMap.get_eq extra1 key hmx
    rw [hk'] at this
    exact (Option.some.inj this).symm
  · exact hsend.symm
  · show e0.deadline = entryDeadline st.extra
    simp only [entryDeadline, he0]
  · show e0.pstable = decide (EntryStable st.extra)
    simp only [EntryStable, he0, Bool.decide_eq_true]
  · show (if AbstractEphemeralLog.LeaderOk ast then _ else none) = _
    rw [hlok]
    simp only [decide_eq_true_eq]
    have hs' : (AbstractEphemeralBroadcast.proxy kctx.unseal_ pcallk crypto stk
        (st.nodes[kdest]!.get! key).get!).extra.send =
          ast.extra.send := hsend.symm
    rw [hs']
  · have hab : atr.base = .local_ kdest ctx l := htb
    have hent : ast.extra.params.entry = theEntry := by
      show (interpretParams st.extra).entry = theEntry
      unfold interpretParams; split <;> rfl
    have hldr : AbstractEphemeralBroadcast.leader e0.params stk.nodes.length =
        AbstractEphemeralLog.leader ast.extra.params ast.nodes.length := by
      rw [show stk.nodes.length = st.nodes.length from hlen1,
        show ast.nodes.length = st.nodes.length from hlen2]
      exact leader_agree st e0 he0 _
    have hsn : ast.extra.send = e0.send := hsend
    have hdast : kdest < ast.nodes.length ∧ ast.nodes[kdest]!.isSome := by
      show kdest <
        (ProofBuilder.semiInterpretNodes interpretNode codec st).length ∧
        (ProofBuilder.semiInterpretNodes interpretNode codec st)[kdest]!.isSome
      obtain ⟨h1', h2'⟩ := semiInterpretNodes_at codec st kdest hdl hds
      exact ⟨h1', by rw [h2']; rfl⟩
    simp only [AbstractEphemeralBroadcast.HonestSendTransitionOk, hkb,
      AbstractEphemeralLog.HonestSendTransitionOk, hab]
    cases l with
    | interrupt =>
      have hzi := entry_zero_interrupted_aux pcall0
        (ProofBuilder.mapParams Function_.identity aparams)
        crypto codec st tr (some q) (by rw [htb]; trivial)
          (by rw [htb]; exact ⟨hdl, hds⟩) rfl
      simp only [htb] at hzi
      obtain ⟨hkb3, hzi2⟩ := hzi
      rw [hkb'] at hzi2 hkb3
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hkb3
      obtain ⟨-, -, hkl3⟩ := hkb3
      subst hkl3
      obtain ⟨hzint, -, -⟩ := hzi2
      have hsp :
          (AbstractEphemeralBroadcast.proxy kctx.unseal_ pcallk crypto stk
          (st.nodes[kdest]!.get! key).get!).extra = e0 := rfl
      have hsz :
          (AbstractEphemeralBroadcast.proxy kctx.unseal_ pcallk crypto stk
          (st.nodes[kdest]!.get! key).get!).size = stk.nodes.length := rfl
      rw [hsp, hsz, hlok, hldr, hsn, hzint, hent]
      simp only [EphemeralLogImplementation.interruptContext, true_and,
          decide_eq_true_eq]
      constructor
      · rintro ⟨hd, hlk, hsnd, hi⟩
        refine ⟨⟨_, honestNode_of_guard hdast⟩, hd, hlk, hsnd, ?_⟩
        revert hi
        cases ctx.interrupt () with
        | send cnum val proof ocert =>
           by_cases hc : cnum = theEntry <;> simp [hc]
        | wake cnum proof => by_cases hc : cnum = theEntry <;> simp [hc]
        | noop => simp
      · rintro ⟨-, hd, hlk, hsnd, hi⟩
        refine ⟨hd, hlk, hsnd, ?_⟩
        revert hi
        cases ctx.interrupt () with
        | send cnum val proof ocert =>
           by_cases hc : cnum = theEntry <;> simp [hc]
        | wake cnum proof => simp
        | noop => simp
    | _ =>
      simp only [false_and, iff_false]
      intro h
      exact hkint.1 h.1

theorem eb_nextExtra_deadline {P M Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractEphemeralBroadcast.StateProxy P)
    (xz' : AbstractEphemeralBroadcast.Summary)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (dest : Nat) (ctx : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : trk.base = .local_ dest ctx l)
    (hR : ¬ AbstractEphemeralBroadcast.Retiring sp.time trk) :
    (AbstractEphemeralBroadcast.nextExtra pcall crypto codec sp xz'
      trk).deadline =
      AbstractEphemeralBroadcast.nextDeadline sp.extra.deadline trk.abs.deadline
        sp.stable sp.time sp.delay xz'.delivered sp.extra.pstable
        (AbstractEphemeralBroadcast.nextExtra pcall crypto codec sp
            xz' trk).pstable
        (if sp.leaderok then
          (if sp.extra.send.isSome ∧ sp.extra.send.get!.2.isSome then some
                                                                       sp.extra.send.get!.1
           else none)
         else none)
        (decide (AbstractEphemeralBroadcast.HonestSendTransitionOk sp trk)) :=
            by
  have hns : (if AbstractEphemeralBroadcast.HonestSendTransitionOk sp trk then
        (match ctx.interrupt () with
          | .send val proof _ => some (val, proof)
          | _ => none)
      else none).isSome = decide
          (AbstractEphemeralBroadcast.HonestSendTransitionOk sp trk) := by
    by_cases hh : AbstractEphemeralBroadcast.HonestSendTransitionOk sp trk
    · have hh' := hh
      simp only [AbstractEphemeralBroadcast.HonestSendTransitionOk, hb] at hh'
      obtain ⟨-, -, -, -, hs⟩ := hh'
      simp only [hh, ↓reduceIte, decide_true]
      revert hs
      cases ctx.interrupt () <;> simp
    · simp [hh]
  unfold AbstractEphemeralBroadcast.nextExtra
  simp only [hb]
  rw [← hns]
  simp only [hR, ↓reduceIte]
  rfl

theorem el_nextExtra_deadline {P M Nonce : Type}
    (pcall : Codec.Bytes M → AbstractEphemeralLog.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : AbstractEphemeralLog.State P)
    (tr : AbstractEphemeralLog.Transition P Nonce)
    (dest : Nat) (ctx : EphemeralLogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l)
    (hs : AbstractEphemeralLog.EntryStepped (pcall codec) st.extra tr.base) :
    (AbstractEphemeralLog.nextExtra (pcall codec) crypto codec st tr).deadline =
      AbstractEphemeralLog.nextCommitDeadline (pcall codec) crypto codec st tr
        (AbstractEphemeralLog.nextExtra (pcall codec) crypto codec st
            tr).pstable := by
  rw [hb] at hs
  unfold AbstractEphemeralLog.nextExtra
  dsimp only
  simp only [hb, hs, not_true_eq_false, ↓reduceIte]

theorem step_entryDeadline {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query)
    (hlc : LogContextStep codec st tr) (hhq : HonestQuery st tr qy)
    (hint : EntriesIntact st) (h1 : InvarAt st)
    (h2 : cparams = ProofBuilder.mapParams Function_.identity aparams)
    (h3 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True))
    (h4 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True))
    (h5 : (match (generalizing := false) tr.base, qy with
      | .local_ dest _ _, some q =>
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
            st dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | .local_ _ _ _, none => False
      | .global _, _ => True)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
    let atrabs := interpretTransition pcall0 cparams crypto codec st tr qy
    let atr : AbstractEphemeralLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := atrabs }
    let res :=
        AbstractEphemeralLog.nextExtra ((interpretPrivateCall pcall0) codec)
        crypto codec ast atr
    res.deadline = (interpretExtra codec st').deadline := by
  intro st' ast atrabs atr res
  subst h2
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (h1.1 theEntry)
  obtain ⟨e0', he0'⟩ := Option.isSome_iff_exists.1 ((step_extra_key_base pcall0
    (ProofBuilder.mapParams Function_.identity aparams) crypto codec st tr
      qy theEntry).1.2
    (h1.1 theEntry))
  have hx := simNext_extra_key_tr pcall0
    (ProofBuilder.mapParams Function_.identity aparams) crypto
    codec st tr qy theEntry
  dsimp only at hx
  rw [he0, he0'] at hx
  simp only at hx
  have hd' : (interpretExtra codec st').deadline = e0'.deadline := by
    show entryDeadline
      (simNext pcall0 (ProofBuilder.mapParams Function_.identity aparams) crypto
      codec st tr qy).extra = _
    simp only [entryDeadline, he0']
  have hd : ast.extra.deadline = e0.deadline := by
    show entryDeadline st.extra = _
    simp only [entryDeadline, he0]
  rw [hd']
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · have hab : atr.base = .global g := htb
    have hr : res.deadline = ast.extra.deadline := by
      simp only [res, AbstractEphemeralLog.nextExtra, hab]
    rw [hr, hd]
    rcases hx with hx | ⟨-, hx⟩
    · rw [hx]
    · rw [hx]
      rw [AbstractEphemeralBroadcast.nextBase_old]
      rw [entryTr_base_global pcall0 _ crypto codec st tr qy theEntry g htb]
  have hab : atr.base = .local_ dest ctx l := htb
  have h3' := h3
  have h4' := h4
  rw [htb] at h3' h4'
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h3'
  subst hq
  obtain ⟨hdl, hds⟩ := h4'
  have hz := entry_zero_stepped_aux pcall0
    (ProofBuilder.mapParams Function_.identity aparams) crypto
    codec st tr (some q) (by rw [htb]; exact ⟨hdl, hds⟩) rfl
  simp only at hz
  obtain ⟨hstep, hloc, hnoop⟩ := hz
  have hastx : ast.extra = interpretExtra codec st := rfl
  by_cases hs :
    AbstractEphemeralLog.EntryStepped (interpretPrivateCall pcall0 codec)
    (interpretExtra codec st) tr.base
  swap
  ·
    have hr : res.deadline = ast.extra.deadline := by
      have hs' : ¬ AbstractEphemeralLog.EntryStepped
          (interpretPrivateCall pcall0 codec) ast.extra atr.base := hs
      rw [hab] at hs'
      simp only [res, AbstractEphemeralLog.nextExtra, hab, hs',
          not_false_eq_true, ↓reduceIte]
    rw [hr, hd]
    rcases hx with hx | ⟨hnn, -⟩
    · rw [hx]
    · exfalso
      rcases hkb :
          (entryTr pcall0 (ProofBuilder.mapParams Function_.identity aparams)
          crypto codec st tr (some q) theEntry).base with g | ⟨kdest, kctx, kl⟩
      · have := hnoop
        rw [hkb] at this hnn
        subst this
        exact hnn
      · exact hs (hstep.2 (by rw [hkb]; trivial))
  have hNX : AbstractEphemeralLog.ValidContextNodes ast.nodes ctx.unseal_ ∧
      AbstractEphemeralLog.ValidContextExtra ast.extra ctx.unseal_ := by
    have hl := hlc
    unfold LogContextStep at hl
    rw [htb] at hl
    obtain ⟨hN, hX, -⟩ := hl ⟨hdl, hds⟩
    exact ⟨hN, hX⟩
  have hkl := hstep.1 hs
  rcases hkb :
      (entryTr pcall0 (ProofBuilder.mapParams Function_.identity aparams) crypto
      codec st tr (some q) theEntry).base with g | ⟨kdest, kctx, kl⟩
  · rw [hkb] at hkl; exact hkl.elim
  have hq5 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st dest (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q := by
    have := h5; simp only [htb] at this; exact this
  have hE := entryDeadline_inputs_agree pcall0
    (ProofBuilder.mapParams Function_.identity aparams)
    crypto codec aparams st tr (some q) hint (honestQuery_some st tr q) h1 rfl
      (by rw [htb]; trivial) rfl
    (by rw [htb]; exact ⟨hdl, hds⟩) (h1.1 theEntry)
    (by rw [htb]; exact h1.2.1 dest theEntry ⟨hdl, hds⟩)
    (by simp only [htb]; exact hq5) hs
  have hD := entry_delivered_agrees pcall0
    (ProofBuilder.mapParams Function_.identity aparams)
    crypto codec aparams st tr (some q) (honestQuery_some st tr q) hint h1
      (h1.1 theEntry) rfl (by rw [htb]; trivial) rfl
    (by rw [htb]; exact ⟨hdl, hds⟩) hs (by simp only [htb]; exact hq5)
    (by simp only [htb]; exact hNX)
  have hF :=
    step_entry_flags pcall0 (ProofBuilder.mapParams Function_.identity aparams)
    crypto codec
    aparams st tr (some q) hlc hint (honestQuery_some st tr q) h1
      (by rw [htb]; rfl) (by rw [htb]; exact ⟨hdl, hds⟩)
  dsimp only at hE hD hF
  rw [htb, hkb] at hE
  rw [hkb] at hD
  obtain ⟨rfl, hku, hxe, ⟨hmem, hget⟩, hsend, hdl0, hps, hdsend, hhon⟩ := hE
  set trk := entryTr pcall0 (ProofBuilder.mapParams Function_.identity aparams)
    crypto codec st tr (some q) theEntry with htrk
  set sp := AbstractEphemeralBroadcast.proxy kctx.unseal_
    (pcall0 (JoinProgram.codecAt codec
    theEntry)) crypto (entrySt st theEntry (h1.1 theEntry))
      (st.nodes[kdest]!.get! theEntry).get!
    with hsp
  set xz' :=
    AbstractEphemeralBroadcast.summarize (AbstractEphemeralBroadcast.nextNodes
    (pcall0 (JoinProgram.codecAt codec theEntry)) crypto
      (JoinProgram.codecAt codec theEntry)
    (entrySt st theEntry (h1.1 theEntry)) trk) kctx.unseal_ with hxz
  set NE := AbstractEphemeralBroadcast.nextExtra
    (pcall0 (JoinProgram.codecAt codec theEntry))
    crypto (JoinProgram.codecAt codec theEntry) sp xz' trk with hNE
  have he0eq : e0' = NE := by
    have h := Dafny.IMap.get_eq _ _ hmem
    rw [hget, ← hxe, he0'] at h
    exact Option.some.inj h
  have hs' :
      AbstractEphemeralLog.EntryStepped ((interpretPrivateCall pcall0) codec)
      ast.extra atr.base := hs
  have hres :=
    el_nextExtra_deadline (interpretPrivateCall pcall0) crypto codec ast atr
    kdest ctx l hab hs'
  have hRO : ¬ AbstractEphemeralBroadcast.Retiring sp.time trk ∧
      AbstractEphemeralBroadcast.RetireOk sp.node trk := by
    have hIn := (entry_step_intact_aux pcall0
      (ProofBuilder.mapParams Function_.identity aparams)
      crypto codec st tr (some q) theEntry h1 hint
        (honestQuery_some st tr q)).2.2
    dsimp only at hIn
    rw [← htrk, hkb] at hIn
    have hm := h1.2.1 kdest theEntry ⟨hdl, hds⟩
    obtain ⟨hl, hat⟩ := nodesOverNat_at_q st.nodes theEntry kdest hdl hds hm
    have hks :
        (ProofBuilder.nodesOverNat st.nodes theEntry)[kdest]!.isSome := by
      rw [hat]; rfl
    have hIn' := hIn ⟨hl, hks⟩
    rw [htb] at hIn'
    obtain ⟨-, -, -, -, -, -, -, hR, hok⟩ := hIn'
    have hn : (entrySt st theEntry (h1.1 theEntry)).nodes[kdest]!.get! =
        (st.nodes[kdest]!.get! theEntry).get! := by
      show (ProofBuilder.nodesOverNat st.nodes theEntry)[kdest]!.get! = _
      rw [hat]; rfl
    rw [hn] at hok
    exact ⟨hR, hok⟩
  have hk :=
    eb_nextExtra_deadline (pcall0 (JoinProgram.codecAt codec theEntry)) crypto
    (JoinProgram.codecAt codec theEntry) sp xz' trk kdest kctx kl hkb hRO.1
  have hdeliv : decide
      (AbstractEphemeralLog.DeliveredAfter ((interpretPrivateCall pcall0) codec)
      crypto codec ast atr) = xz'.delivered := decide_eq_decide.mpr hD.2
  have hhd : decide (AbstractEphemeralLog.HonestSendTransitionOk ast atr) =
      decide (AbstractEphemeralBroadcast.HonestSendTransitionOk sp trk) :=
    decide_eq_decide.mpr (by have h := hhon.symm; rwa [← htb] at h)
  have hpsr : res.pstable = NE.pstable := by
    rw [hF, ← he0eq]
    show decide (EntryStable
      (simNext pcall0 (ProofBuilder.mapParams Function_.identity aparams)
      crypto codec st tr (some q)).extra) = _
    simp only [EntryStable, he0', Bool.decide_eq_true]
  have hwd : atr.abs.deadline = NE.deadline := by
    rw [← he0eq, ← hd']
    rfl
  rw [he0eq, hres]
  unfold AbstractEphemeralLog.nextCommitDeadline
  rw [hdeliv, hhd, hpsr, hwd, hdsend, ← hdl0, hk]
  exact commit_deadline_idempotent _ _ _ _ _ _ _ _ _ _

theorem stepNode_unstepped {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (h1 : EntriesInState st.extra)
    (h2 : ∀ num : SeqNum, Dafny.IMap.Mem node num)
    (h3 : let rtr := simRtr pcall0 cparams crypto codec st tr qy
      ¬ (match rtr.base with
          | .local_ dest _ _ => dest = id
          | .global _ => False)) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
        st rtr id node = node :=
  stepNode_unstepped_aux pcall0 cparams crypto codec st tr qy id node h1 h2 h3

theorem step_byzantine_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st)
    (h2 : (match tr.base with
      | .local_ _ _ _ => True
      | .global _ => False))
    (h3 : match tr.base with
      | .local_ dest _ _ => ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome)
      | .global _ => False) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    st'.extra = st.extra ∧
    st'.nodes = st.nodes :=
  step_byzantine_local_aux pcall0 cparams crypto codec st tr qy h1 h3

theorem cert_value_monotone {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (cert : ValueCertificate) (val : ViewValue) (hint : EntriesIntact st)
    (hhq : HonestQuery st tr qy) (h1 : InvarAt st)
    (h2 : interpretCertValue pcall0 codec (interpretPrivate st)
        cert = some val) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    interpretCertValue pcall0 codec (interpretPrivate st') cert = some val :=
  cert_value_monotone_aux pcall0 cparams crypto codec st tr qy cert val h2

theorem stepNode_prepare_certified {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (num : SeqNum)
    (hint : EntriesIntact st) (hhq : HonestQuery st tr qy) (h1 : InvarAt st)
    (h2 : match tr.base with
      | .local_ dest _ _ => id = dest
      | .global _ => False)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
        st.nodes[id]!.get! = node)
    (h4 : qy.isSome)
    (h5 : (match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
            st dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec
            pcall0) st rtr id
        node
    Dafny.IMap.Mem node num ∧ Dafny.IMap.Mem node1 num ∧
    ((node1 num).get!.pcert ≠ (node num).get!.pcert →
      (node1 num).get!.pcert.isSome ∧
      interpretCertValue pcall0 codec (interpretPrivate st)
        (node1 num).get!.pcert.get!.1
        = some (node1 num).get!.pcert.get!.2) := by
  cases qy with
  | none => simp at h4
  | some q =>
    apply stepNode_prepare_certified_aux pcall0 cparams crypto codec st tr
      (some q) id node num h1 hint hhq h3
    revert h5
    cases tr.base <;> exact fun h => h

theorem step_preparesCertified {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (hint : EntriesIntact st) (hhq : HonestQuery st tr qy) (h1 : InvarAt st)
    (h2 : PreparesCertified pcall0 codec st) (h3 : ProofBuilder.QueryValidity
      crypto codec
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy) :
    PreparesCertified pcall0 codec
      (simNext pcall0 cparams crypto codec st tr qy) :=
  step_preparesCertified_aux pcall0 cparams crypto codec st tr qy
    h1 hint hhq h2 h3

theorem entry_node_step_rule {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum)
    (h1 : InvarAt st) (h2 : EntriesIntact st) (h3 : HonestQuery st tr qy)
    (h4 : id < st.nodes.length ∧ st.nodes[id]! = some node) :
    (Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem node key) ∧
    ¬ (node key).get!.retired ∧
    (let rtr := simRtr pcall0 cparams crypto codec st tr qy
     let node1 :=
       ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec
           pcall0) st rtr id
       node
     let trk := entryTr pcall0 cparams crypto codec st tr qy key
     let stk := entrySt st key (h1.1 key)
     let codeck := JoinProgram.codecAt codec key
     Dafny.IMap.Mem node1 key ∧
     (node1 key).get! =
       AbstractEphemeralBroadcast.nextNode (pcall0 codeck) crypto codeck stk trk
         id (node key).get! ∧
     (¬ (match trk.base with
         | .local_ kdest _ _ => kdest = id
         | .global _ => False) →
       (node1 key).get! = (node key).get!) ∧
     (match trk.base with
      | .local_ kdest kctx _ =>
        kdest = id →
        (match tr.base with
          | .local_ dest _ _ => dest = id
          | .global _ => False) ∧
        qy.isSome ∧
        stk.nodes[id]! = some (node key).get! ∧
        ¬ kctx.retire () ∧
        ¬ AbstractEphemeralBroadcast.Retiring st.time trk ∧
        AbstractEphemeralBroadcast.RetireOk (node key).get! trk ∧
        (node1 key).get! =
          AbstractEphemeralBroadcast.nextNodeRule (pcall0 codeck) crypto codeck
            (AbstractEphemeralBroadcast.proxy kctx.unseal_
              (pcall0 codeck) crypto stk (node key).get!) trk
      | .global _ => True)) := by
  have hs : st.nodes[id]!.isSome := by rw [h4.2]; rfl
  have hn : st.nodes[id]!.get! = node := by rw [h4.2]; rfl
  have hm :
      Dafny.IMap.Mem node key := by rw [← hn]; exact h1.2.1 id key ⟨h4.1, hs⟩
  have hnr : ¬ (node key).get!.retired := by
    have := h2 id key ⟨h4.1, hs, by rw [hn]; exact hm⟩
    rw [hn] at this; exact this
  refine ⟨⟨h1.1 key, hm⟩, hnr, ?_⟩
  intro rtr node1 trk stk codeck
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 key)
  have hE : e = Dafny.IMap.get st.extra key (h1.1 key) := by
    have := Dafny.IMap.get_eq st.extra key (h1.1 key)
    rw [he] at this; exact Option.some.inj this
  have hnext :=
      sim_node_key_next pcall0 cparams crypto codec st tr qy id node key e he hm
  have hm1 : Dafny.IMap.Mem node1 key :=
    (sim_node_key pcall0 cparams crypto codec st tr qy id node key).1.2
      ⟨h1.1 key, hm⟩
  subst hE
  have hnext' : (node1 key).get! =
      AbstractEphemeralBroadcast.nextNode (pcall0 codeck) crypto codeck stk trk
        id (node key).get! := hnext
  refine ⟨hm1, hnext', ?_, ?_⟩
  · intro hnl
    rw [hnext']
    rcases hb : trk.base with g | ⟨kdest, kctx, kl⟩
    · simp only [AbstractEphemeralBroadcast.nextNode, hb]
    · rw [hb] at hnl
      have hne : ¬ id = kdest := fun h => hnl h.symm
      simp only [AbstractEphemeralBroadcast.nextNode, hb, hne, ↓reduceIte]
  · rcases hb : trk.base with g | ⟨kdest, kctx, kl⟩
    · trivial
    · dsimp only
      intro hkd
      subst hkd
      obtain ⟨ctx, l, htb, -, -⟩ :=
        entryTr_local_shape pcall0 cparams crypto codec st tr qy key
        kdest kctx kl hb
      have hq : qy.isSome := by
        have := h3; unfold HonestQuery
            at this; rw [htb] at this; exact this ⟨h4.1, hs⟩
      have hI :=
        sim_node_key_intact pcall0 cparams crypto codec st tr qy kdest node
        key h1 h2 h3 h4
        _ he kctx kl hb
      obtain ⟨-, hat⟩ := nodesOverNat_at_q st.nodes key kdest h4.1 hs
          (h1.2.1 kdest key ⟨h4.1, hs⟩)
      rw [hn] at hat
      refine ⟨by rw [htb], hq, hat, hI.1, hI.2.2.1, hI.2.2.2, ?_⟩
      rw [hnext']
      simp only [AbstractEphemeralBroadcast.nextNode, hb, ↓reduceIte]
      rfl

theorem honestQuery_of_validity {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h : ProofBuilder.QueryValidity crypto codec
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy) :
    HonestQuery st tr qy := by
  unfold HonestQuery
  obtain ⟨h1, -⟩ := h
  revert h1
  cases tr.base with
  | local_ dest ctx l => exact fun h1 hd => h1.1 hd
  | global g => exact fun _ => trivial

theorem eb_nextNodeRule_retired {P M Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractEphemeralBroadcast.StateProxy P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (hR : ¬ AbstractEphemeralBroadcast.Retiring sp.time trk) :
    (AbstractEphemeralBroadcast.nextNodeRule pcall crypto codec
      sp trk).retired = sp.node.retired := by
  unfold AbstractEphemeralBroadcast.nextNodeRule
  dsimp only
  simp only [hR, ↓reduceIte]
  repeat' split
  all_goals rfl

theorem step_entriesIntact {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : EntriesIntact st) (h3 : ProofBuilder.QueryValidity
      crypto codec
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy) :
    EntriesIntact (simNext pcall0 cparams crypto codec st tr qy) := by
  have hhq := honestQuery_of_validity pcall0 cparams crypto codec st tr qy h3
  intro id num ⟨hid', hs', hm'⟩
  obtain ⟨hid, hs⟩ :=
      simNext_node_back pcall0 cparams crypto codec st tr qy id ⟨hid', hs'⟩
  obtain ⟨-, -, hor⟩ :=
      simNext_nodeAt pcall0 cparams crypto codec st tr qy id ⟨hid, hs⟩
  have hm := h1.2.1 id num ⟨hid, hs⟩
  have hr0 := h2 id num ⟨hid, hs, hm⟩
  rcases hor with h | h
  · rw [h]; exact hr0
  · rw [h]
    obtain ⟨-, -, -, -, hnl, hloc⟩ :=
      entry_node_step_rule pcall0 cparams crypto codec st tr qy id
      st.nodes[id]!.get! num h1 h2 hhq (nodeAt_some st id ⟨hid, hs⟩)
    revert hnl hloc
    rcases (entryTr pcall0 cparams crypto codec st tr qy num).base with
      g | ⟨kdest, kctx, kl⟩
    · intro hnl _
      rw [hnl (fun h => h.elim)]; exact hr0
    · intro hnl hloc
      by_cases hkd : kdest = id
      · obtain ⟨-, -, -, -, hR, -, heq⟩ := hloc hkd
        rw [heq, eb_nextNodeRule_retired _ _ _ _ _ hR]
        exact hr0
      · rw [hnl hkd]; exact hr0

theorem step_invar {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (hint : EntriesIntact st) (hhq : HonestQuery st tr qy) (h : InvarAt st) :
    InvarAt (simNext pcall0 cparams crypto codec st tr qy) :=
  step_invar_aux pcall0 cparams crypto codec st tr qy h

theorem stepNode_viewProof {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (hinv : InvarAt st)
    (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (hnode : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (h1 : EntriesInState st.extra) (h2 : Dafny.IMap.Mem node theEntry) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
        st rtr id
      node
    Dafny.IMap.Mem node1 theEntry ∧
    ((node theEntry).get!.vproof.isSome →
      (node1 theEntry).get!.vproof = (node theEntry).get!.vproof) :=
  stepNode_viewProof_aux pcall0 cparams crypto codec st tr qy id node
    theEntry hinv hint hhq hnode h1 h2

theorem stepNode_viewProof_filter {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (hinv : InvarAt st)
    (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (hnode : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (h1 : EntriesInState st.extra) (h2 : Dafny.IMap.Mem node theEntry)
    (h3 : (match tr.base with
      | .local_ _ _ _ => True
      | .global _ => False))
    (h4 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => False))
    (h5 : qy.isSome)
    (h6 : match tr.base with
      | .local_ _ ctx _ => AbstractEphemeralLog.ValidContextInterrupt ctx
      | .global _ => False) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec
            pcall0) st rtr id
        node
    match tr.base with
    | .local_ _ ctx _ =>
      let u := ctx.unseal_
      Dafny.IMap.Mem node1 theEntry ∧
      ((node theEntry).get!.vproof.isNone ∧
        (node1 theEntry).get!.vproof.isSome →
        let pf := (node1 theEntry).get!.vproof.get!.1
        (u pf ()).isSome ∧
        (node1 theEntry).get!.vproof =
          some (pf, (u pf ()).get!.1, (u pf ()).get!.2))
    | .global _ => True :=
  stepNode_viewProof_filter_aux pcall0 cparams crypto codec st tr qy id node
    hinv hint hhq hnode h1 h2 h4 h5 h6

theorem stepNode_prepare {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (node : Node) (key : SeqNum)
    (hinv : InvarAt st) (hint : EntriesIntact st) (hhq : HonestQuery st tr qy)
    (hnode : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (h1 : EntriesInState st.extra) (h2 : Dafny.IMap.Mem node key) :
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
        st rtr id
      node
    Dafny.IMap.Mem node1 key ∧
    ((node key).get!.pcert.isSome → (node1 key).get!.pcert.isSome) :=
  stepNode_prepare_aux pcall0 cparams crypto codec st tr qy id node key
    hinv hint hhq hnode h1 h2

theorem entry_commit_step_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) (id : NodeID)
    (node : Node) (num : SeqNum)
    (hhq : HonestQuery st tr qy) (hint : EntriesIntact st) (h1 : InvarAt st)
    (h3 : match tr.base with
      | .local_ dest _ _ => id = dest
      | .global _ => False)
    (h4 : id < st.nodes.length ∧ st.nodes[id]! = some node)
    (h5 : qy.isSome)
    (h6 : (let spec :=
        AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
            (Nonce := Nonce)
      match (generalizing := false) qy with
      | some q =>
        ((ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec).Qyp
            crypto codec pcall0) st id
            (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | none => False))
 :
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let rtr := simRtr pcall0 cparams crypto codec st tr qy
    let node1 :=
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec
            pcall0) st rtr id
        node
    let lc := logCommit pcall0 crypto codec st tr
    Dafny.IMap.Mem node num ∧ Dafny.IMap.Mem node1 num ∧
        Dafny.IMap.Mem st.extra num ∧
    ((node num).get!.ccert.isSome → (node1 num).get!.ccert =
        (node num).get!.ccert) ∧
    ((node num).get!.ccert.isNone ∧ (node1 num).get!.ccert.isSome ↔
      lc.isSome ∧ lc.get!.1 = num) ∧
    ((node num).get!.ccert.isNone ∧ (node1 num).get!.ccert.isSome →
      match st.extra num with
      | some e =>
        e.send.isSome ∧
        (node1 num).get!.ccert.get!.2 = e.send.get!.1 ∧
        lc.get!.2.2 = e.send.get!.1
      | none => False) :=
  entry_commit_step_at_aux pcall0 crypto codec aparams st tr qy id node num h1
    hint hhq h3 h4 h5 h6

theorem el_extraState_ext {P : Type} (a b : AbstractEphemeralLog.ExtraState P)
    (h1 : a.params = b.params) (h2 : a.priv = b.priv) (h3 : a.send = b.send)
    (h4 : a.sentry = b.sentry)
    (h6 : a.evalues = b.evalues) (h7 : a.pstable = b.pstable)
    (h8 : a.deadline = b.deadline) : a = b := by
  cases a; cases b
  simp only at h1 h2 h3 h4 h6 h7 h8
  subst h1 h2 h3 h4 h6 h7 h8
  rfl

theorem extra_step_agrees {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query)
    (hlc : LogContextStep codec st tr) (hint : EntriesIntact st)
    (hhq : HonestQuery st tr qy) (h1 : InvarAt st)
    (h2 : (match tr.base with
      | .local_ _ _ _ => qy.isSome
      | .global _ => True))
    (h3 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => True))
    (h4 : (match (generalizing := false) tr.base, qy with
      | .local_ dest _ _, some q =>
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
            st dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | .local_ _ _ _, none => False
      | .global _, _ => True)) :
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
    let atrabs := interpretTransition pcall0 cparams crypto codec st tr qy
    let atr : AbstractEphemeralLog.Transition (Private P) Nonce :=
      { base := tr.base, abs := atrabs }
    interpretExtra codec st' =
      AbstractEphemeralLog.nextExtra ((interpretPrivateCall pcall0) codec)
        crypto codec ast atr := by
  intro cparams st' ast atrabs atr
  set res :=
    AbstractEphemeralLog.nextExtra ((interpretPrivateCall pcall0) codec)
    crypto codec ast atr
    with hres
  have hsend : res.send = (interpretExtra codec st').send := by
    show AbstractEphemeralLog.nextSend (interpretPrivateCall pcall0 codec)
      crypto ast atr = entrySend st'.extra
    have has : ast.extra.send = entrySend st.extra := rfl
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 theEntry)
    have hk :=
        step_extra_key pcall0 cparams crypto codec st tr qy theEntry h1 hint hhq
    dsimp only at hk
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (hk.1.2 (h1.1 theEntry))
    have hes : entrySend st.extra = e.send := by simp only [entrySend, he]
    have hes' : entrySend st'.extra = e'.send := by
      have he'' : st'.extra theEntry = some e' := he'
      simp only [entrySend, he'']
    unfold AbstractEphemeralLog.nextSend
    rw [has]
    by_cases hs0 : (entrySend st.extra).isSome
    · simp only [hs0, ↓reduceIte]
      have hsk := hk.2.2.1
      rw [he, he'] at hsk
      simp only at hsk
      rw [hes, hes', hsk (hes ▸ hs0)]
    · simp only [hs0, Bool.false_eq_true, ↓reduceIte]
      have so :=
        step_entrySend_origin pcall0 cparams crypto codec st tr qy h1 hint hhq
        h3 h2 (h1.1 theEntry) h1.2.1 (by simpa using hs0)
      dsimp only at so
      have hlen : ast.nodes.length = st.nodes.length :=
        ProofBuilder.semiInterpretNodes_spec _ _ _
      have hpar : ast.extra.params = interpretParams st.extra := rfl
      have hlok : AbstractEphemeralLog.LeaderOk ast ↔
          (AbstractEphemeralLog.leader (interpretParams st.extra)
            st.nodes.length < st.nodes.length ∧
            st.nodes[AbstractEphemeralLog.leader (interpretParams st.extra)
              st.nodes.length]!.isSome) := by
        rw [AbstractEphemeralLog.leaderOk_iff]
        dsimp only
        rw [hlen, hpar]
        have : ast.nodes = ProofBuilder.semiInterpretNodes interpretNode
            codec st := rfl
        simp only [this, semi_interpret_is_some]
      have hent : ast.extra.params.entry = theEntry := by
        show (interpretParams st.extra).entry = theEntry
        unfold interpretParams; split <;> rfl
      by_cases hH : AbstractEphemeralLog.HonestSendTransitionOk ast atr
      · simp only [hH, ↓reduceIte]
        have hH' := hH
        have hab : atr.base = tr.base := rfl
        simp only [AbstractEphemeralLog.HonestSendTransitionOk, hab] at hH'
        rw [hab]
        rcases htb : tr.base with g | ⟨dest, ctx, l⟩
        · rw [htb] at hH'; exact hH'.elim
        · rw [htb] at hH' so
          obtain ⟨hl, -, hd, hlk, -, hsnd, hnum⟩ := hH'
          rw [hlen, hpar] at hd
          dsimp only
          cases hci : ctx.interrupt () with
          | send num val proof ocert =>
            have hnum' : num = theEntry := by simpa only [hci, hent] using hnum
            have so2 :=
                so.2 ⟨hl, hd, hlok.1 hlk, by simp only [hci]; exact hnum'⟩
            simp only [hci] at so2 ⊢
            exact so2.symm
          | _ => simp only [hci] at hsnd
      · simp only [hH, ↓reduceIte]
        have hn0 : entrySend st.extra = none := by simpa using hs0
        by_cases hS' : (entrySend st'.extra).isSome
        ·
          have so1 := so.1 hS'
          have hab : atr.base = tr.base := rfl
          rcases htb : tr.base with g | ⟨dest, ctx, l⟩
          · rw [htb] at so1; exact so1.elim
          · rw [htb] at so1
            obtain ⟨hdl, hds, hor⟩ := so1
            have hdast : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome := by
              refine ⟨hlen ▸ hdl, ?_⟩
              show (ProofBuilder.semiInterpretNodes interpretNode codec
                  st)[dest]!.isSome
              rw [semi_interpret_is_some]; exact hds
            rcases hor with ⟨hl, hd, hlk, hc⟩ | ⟨hl, hnlk, hto, hev⟩
            · exfalso
              apply hH
              simp only [AbstractEphemeralLog.HonestSendTransitionOk, hab, htb]
              refine ⟨hl, ⟨_, honestNode_of_guard hdast⟩, by rw [hlen, hpar];
                                                              exact
                                                              hd, hlok.2 hlk,
                by rw [has, hn0]; rfl, ?_⟩
              cases hci : ctx.interrupt () with
              | send num val proof ocert =>
                simp only [hci] at hc
                simp only [hent]
                exact ⟨trivial, hc.1⟩
              | _ => simp only [hci] at hc
            · cases l with
              | message created src msg presigs =>
                simp only [EnumeratedNetwork.transitionEvent] at hev
                obtain ⟨hpp, hun, hst⟩ := hev
                have hM : AbstractEphemeralLog.MaliciousSendTransitionOk
                    (interpretPrivateCall pcall0 codec) crypto ast atr := by
                  simp only [AbstractEphemeralLog.MaliciousSendTransitionOk,
                    hab, htb, EnumeratedNetwork.transitionEvent]
                  exact ⟨trivial, ⟨_, honestNode_of_guard hdast⟩,
                    fun h => hnlk (hlok.1 h), hto, by rw [has, hn0]; rfl,
                    hS', hpp, hun⟩
                simp only [hM, ↓reduceIte, EnumeratedNetwork.transitionEvent]
                rw [hst]
                rfl
              | _ => exact hl.elim
        · have hM : ¬ AbstractEphemeralLog.MaliciousSendTransitionOk
              (interpretPrivateCall pcall0 codec) crypto ast atr := by
            intro hM
            unfold AbstractEphemeralLog.MaliciousSendTransitionOk at hM
            split at hM
            · exact hS' hM.2.2.2.2.2.1
            · exact hM
          simp only [hM, ↓reduceIte]
          rw [hn0]
          exact (Option.not_isSome_iff_eq_none.mp hS').symm
  symm
  apply el_extraState_ext
  ·
    show interpretParams st.extra = interpretParams st'.extra
    have hk := step_extra_key pcall0 cparams crypto codec st tr qy 0 h1 hint hhq
    dsimp only at hk
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1.1 0)
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (hk.1.2 (h1.1 0))
    have hp := hk.2.1
    rw [he, he'] at hp
    simp only at hp
    have he'' : st'.extra 0 = some e' := he'
    simp only [interpretParams, he, he'', hp]
  ·
    show (if AbstractEphemeralLog.CheckPrepareCertificateMonotonic
        (interpretPrivateCall pcall0 codec).certx (interpretPrivate st)
          (interpretPrivate st')
      then interpretPrivate st' else interpretPrivate st) = interpretPrivate st'
    rw [ite_eq_left_iff]
    intro hn
    exfalso
    apply hn
    intro cert hc
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hc
    show interpretCertValue pcall0 codec _ cert =
        interpretCertValue pcall0 codec _ cert
    have hv' : interpretCertValue pcall0 codec (interpretPrivate st) cert =
        some v := hv
    rw [hv', cert_value_monotone pcall0 cparams crypto codec st tr qy cert v
        hint hhq h1 hv']
  · exact hsend
  ·
    show (if res.send.isSome then some ast.extra.params.entry else none) =
      (if (entrySend st'.extra).isSome then some theEntry else none)
    have hent : ast.extra.params.entry = theEntry := by
      show (interpretParams st.extra).entry = theEntry
      unfold interpretParams; split <;> rfl
    rw [hsend, hent]
    rfl
  ·
    have hE := fun p => entryValues_step pcall0 cparams crypto codec st tr qy p
        h1 hint hhq h3 h2
    have hN :=
        fun p => node_values_step pcall0 cparams crypto codec st tr qy p h1.1 h2
    have hP :=
        fun p => node_proofs_step pcall0 cparams crypto codec st tr qy p h1
        hint hhq h1.1 h2
    have hX : (interpretExtra codec st').evalues =
        entryValues st'.extra st'.nodes := rfl
    have hW : atrabs.evalues = entryValues st'.extra st'.nodes := rfl
    have hA : ast.extra.evalues = entryValues st.extra st.nodes := rfl
    rw [hX, hres]
    unfold AbstractEphemeralLog.nextExtra
    dsimp only
    rw [hW, hA]
    simp only [atr]
    rcases htb : tr.base with g | ⟨dest, ctx, l⟩
    · simp only
      ext p
      simp only [entryValues, Set.mem_ofPred_eq]
      simp only [htb] at hE hN hP
      constructor
      · rintro (h | h | h)
        · exact Or.inl ((hE p).1 h)
        · exact Or.inr (Or.inl ((hN p).1 h))
        · exact Or.inr (Or.inr ((hP p).1 h))
      · rintro (h | h | h)
        · exact Or.inl ((hE p).2.1 h)
        · by_cases hn : NodeValueAt st.nodes p
          · exact Or.inr (Or.inl hn)
          · exact ((hN p).2 ⟨h, hn⟩).elim
        · by_cases hn : NodeProofAt st.nodes p
          · exact Or.inr (Or.inr hn)
          · exact ((hP p).2.1 ⟨h, hn⟩).elim
    · simp only
      simp only [htb] at hE hN hP
      have hsub :
          entryValues st.extra st.nodes ⊆ entryValues st'.extra st'.nodes := by
        rintro p (h | h | h)
        · exact Or.inl ((hE p).1 h)
        · exact Or.inr (Or.inl ((hN p).1 h))
        · exact Or.inr (Or.inr ((hP p).1 h))
      have hv : AbstractEphemeralLog.ValidContextInterrupt ctx := by
        have hl := hlc
        unfold LogContextStep at hl
        rw [htb] at hl
        have h3' := h3
        rw [htb] at h3'
        exact (hl h3').2.2
      ext p
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact hsub h
        · exact h
      · intro h
        by_cases hin : p ∈ entryValues st.extra st.nodes
        · exact Or.inl hin
        · refine Or.inr ⟨h, ?_⟩
          simp only [entryValues, Set.mem_ofPred_eq, not_or] at hin
          obtain ⟨hn1, hn2, hn3⟩ := hin
          rcases h with h | h | h
          · exact (hE p).2.2 ⟨hv, h, hn1⟩
          · exact (hN p).2 ⟨h, hn2⟩
          · exact (hP p).2.2 ⟨h, hn3⟩ hv
  · exact step_entry_flags pcall0 cparams crypto codec aparams st tr qy
        hlc hint hhq h1 h2 h3
  · exact step_entryDeadline pcall0 cparams crypto codec aparams
        st tr qy hlc hhq hint h1 rfl h2 h3 h4

theorem transition_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx := ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx.ctx0 EphemeralLogImplementation.context (Invar pcall0)
      interpretExtra interpretNode (interpretTransition pcall0 cparams)
      (vx.extra' crypto codec pcall0)
        (AbstractEphemeralLog.nextBase (interpretPrivateCall pcall0 codec)
          crypto codec) (vx.node' crypto codec pcall0)
      vx.Tickp (vx.Qyp crypto codec pcall0)
        AbstractEphemeralLog.HonestContextStep
      st tr qy := by
  intro spec cparams vx
  rintro ⟨⟨hI1, hpc, hint⟩, hqv, hcs⟩
  have hlc := logContextStep_of_honest codec st tr _ hcs
  have hhq := honestQuery_of_validity pcall0 cparams crypto codec st tr qy hqv
  refine ⟨⟨step_invar pcall0 cparams crypto codec st tr qy hint hhq hI1,
    step_preparesCertified pcall0 cparams crypto codec st tr qy hint
      hhq hI1 hpc hqv,
    step_entriesIntact pcall0 cparams crypto codec st tr qy hI1 hint hqv⟩, ?_⟩
  show interpretExtra codec (simNext pcall0 cparams crypto codec st tr qy) = _
  rw [AbstractEphemeralLog.nextBase_old]
  obtain ⟨hq1, hq2⟩ := hqv
  rcases htb : tr.base with g | ⟨dest, ctx, l⟩
  · simp only [htb] at hq1 hq2 ⊢
    have hE :=
      extra_step_agrees pcall0 crypto codec aparams st tr qy hlc hint hhq hI1
      (by rw [htb]; trivial) (by rw [htb]; trivial) (by simp only [htb])
    simp only [htb] at hE
    simp only [ite_false]
    exact hE
  · simp only [htb] at hq1 hq2 ⊢
    by_cases hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome
    · have hdast :
          dest < (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st).nodes.length ∧
            (ProofBuilder.semiInterpretStateExtra codec
          interpretExtra interpretNode st).nodes[dest]!.isSome := by
        show dest <
          (ProofBuilder.semiInterpretNodes interpretNode codec st).length ∧
          (ProofBuilder.semiInterpretNodes interpretNode codec st)[dest]!.isSome
        rw [ProofBuilder.semiInterpretNodes_spec, semi_interpret_is_some]; exact
            hd
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (hq1.1 hd)
      subst hq
      have hE := extra_step_agrees pcall0 crypto codec aparams st tr
        (some q) hlc hint hhq hI1 (by rw [htb]; rfl) (by rw [htb]; exact hd)
        (by simp only [htb]; exact hq2 q rfl)
      simp only [htb] at hE
      simp only [hdast]
      exact hE
    · have hdast :
          ¬ (dest < (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st).nodes.length ∧
            (ProofBuilder.semiInterpretStateExtra codec
          interpretExtra interpretNode st).nodes[dest]!.isSome) := by
        show ¬ (dest <
          (ProofBuilder.semiInterpretNodes interpretNode codec st).length ∧
          (ProofBuilder.semiInterpretNodes interpretNode codec
              st)[dest]!.isSome)
        rw [ProofBuilder.semiInterpretNodes_spec, semi_interpret_is_some]; exact
            hd
      simp only [hdast, not_false_eq_true, ↓reduceIte]
      obtain ⟨hx, hn⟩ :=
        step_byzantine_local pcall0 cparams crypto codec st tr qy hI1
        (by rw [htb]; trivial) (by rw [htb]; exact hd)
      show interpretExtra codec (simNext pcall0 cparams crypto codec st tr qy) =
        interpretExtra codec st
      simp only [interpretExtra, interpretPrivate, hx, hn]

theorem el_node_ext (a b : AbstractEphemeralLog.Node)
    (h1 : a.vproof = b.vproof) (h2 : a.pcert = b.pcert) (h3 : a.ccert = b.ccert)
    (h4 : a.vcommit = b.vcommit) (h5 : a.ventry = b.ventry) : a = b := by
  cases a; cases b
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

theorem simNext_node_local_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (dest : Nat) (ctx : EphemeralLogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (htb : tr.base = .local_ dest ctx l) (id : NodeID) (node : Node)
    (h : id < st.nodes.length ∧ st.nodes[id]! = some node) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    st'.nodes[id]! = some
        (((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
          codec pcall0) st
      (simRtr pcall0 cparams crypto codec st tr qy) id node) := by
  intro st'
  have hshape :=
    (next_shape   (simVertex (M := M) (P := P) (Nonce := Nonce)).Tickp
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto codec pcall0)
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
    st (simRtr pcall0 cparams crypto codec st tr qy)).2
  obtain ⟨c, hc, -⟩ :=
      simRtr_local pcall0 cparams crypto codec st tr qy dest ctx l htb
  rw [hc] at hshape
  have hn : st'.nodes = ProofBuilder.nextNodes
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
        st
      (simRtr pcall0 cparams crypto codec st tr qy) := hshape.2
  rw [hn]
  have hl : id < (ProofBuilder.nextNodes
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
        st
      (simRtr pcall0 cparams crypto codec st tr qy)).length := by
    rw [ProofBuilder.nextNodes_spec]; exact h.1
  have h2 := h.2
  rw [getElem!_pos _ id hl]
  rw [getElem!_pos st.nodes id h.1] at h2
  simp only [ProofBuilder.nextNodes, Dafny.Seq.gen, Fin.getElem_fin,
      List.getElem_ofFn]
  simp only [h2]

theorem transition_node_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) (id : NodeID) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx := ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0 EphemeralLogImplementation.context (Invar pcall0)
      interpretExtra interpretNode (interpretTransition pcall0 cparams)
      (vx.extra' crypto codec pcall0)
        (AbstractEphemeralLog.nextBase (interpretPrivateCall pcall0 codec)
          crypto codec) (vx.node' crypto codec pcall0)
      (AbstractEphemeralLog.nextNode (interpretPrivateCall pcall0 codec) crypto
          codec)
      vx.Tickp (vx.Qyp crypto codec pcall0)
        AbstractEphemeralLog.HonestContextStep
      st tr qy id := by
  intro spec cparams vx h
  obtain ⟨⟨hinv, hpc, hint⟩, ⟨hq1, hq2⟩, hil, his, hcs⟩ := h
  have hlc := logContextStep_of_honest codec st tr _ hcs
  dsimp only
  generalize hn : st.nodes[id]!.get his = n
  have hnode : st.nodes[id]! = some n := by rw [← hn]; simp
  have hin : EntriesInNodes st.nodes := hinv.2.1
  have hmn : ∀ k, Dafny.IMap.Mem n k := by
    intro k; have := hin id k ⟨hil, his⟩; rwa [hnode] at this
  split
  · rfl
  next dest ctx l htb =>
    show interpretNodeAt
        (((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
            codec pcall0) st
        (simRtr pcall0 cparams crypto codec st tr qy) id n) =
      AbstractEphemeralLog.nextNode ((interpretPrivateCall pcall0) codec) crypto
        codec
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
            interpretNode st)
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy } id
        (interpretNodeAt n)
    obtain ⟨c, hc, -⟩ :=
        simRtr_local pcall0 cparams crypto codec st tr qy dest ctx l htb
    by_cases hid : id = dest
    swap
    · rw
        [stepNode_unstepped pcall0 cparams crypto codec st tr qy id n hinv.1 hmn
        (by simp only; rw [hc]; exact fun h => hid h.symm)]
      simp only [AbstractEphemeralLog.nextNode, htb, hid, ↓reduceIte]
    subst hid
    have hqs : qy.isSome := by
      have := hq1; rw [htb] at this; exact this.1 ⟨hil, his⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hqs
    subst hq
    have hqyp :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
          st id
        (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
      have := hq2 q rfl; rw [htb] at this ⊢; exact this
    set node1 := ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto
            codec pcall0) st
        (simRtr pcall0 cparams crypto codec st tr (some q)) id n with hnode1
    have hst'n :=
      simNext_node_local_at pcall0 cparams crypto codec st tr (some q)
      id ctx l htb id n ⟨hil, hnode⟩
    have hlen' : id <
        (simNext pcall0 cparams crypto codec st tr (some q)).nodes.length := by
      rw [(simNext_nodes pcall0 cparams crypto codec st tr (some q)).1]; exact
          hil
    have hW : (interpretTransition pcall0 cparams crypto codec st tr
          (some q)).vproof = (interpretNodeAt node1).vproof.map (·.1) ∧
        (interpretTransition pcall0 cparams crypto codec st tr
          (some q)).nprepare = (interpretNodeAt node1).pcert := by
      simp only [interpretTransition, htb]
      simp only at hst'n
      simp only [hst'n, hlen', Option.isSome_some, and_self, ↓reduceIte,
          Option.get!_some]
      exact ⟨rfl, rfl⟩
    simp only [AbstractEphemeralLog.nextNode, htb, ↓reduceIte]
    have hm0 : Dafny.IMap.Mem n theEntry := hmn theEntry
    obtain ⟨hm1, hvp⟩ :=
      stepNode_viewProof pcall0 cparams crypto codec st tr (some q) id n
      hinv hint (honestQuery_some st tr q) ⟨hil, hnode⟩ hinv.1 hm0
    rw [← hnode1] at hm1 hvp
    apply el_node_ext
    · simp only [AbstractEphemeralLog.nextNodeLocal]
      rw [hW.1]
      have hi1 : (interpretNodeAt node1).vproof =
          (node1 theEntry).get!.vproof := by
        simp only [interpretNodeAt, hm1, ↓reduceIte]
      have hi0 : (interpretNodeAt n).vproof = (n theEntry).get!.vproof := by
        simp only [interpretNodeAt, hm0, ↓reduceIte]
      rw [hi1, hi0]
      by_cases ha : (n theEntry).get!.vproof.isSome
      · simp only [ha, ↓reduceIte]; exact hvp ha
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        have ha' : (n theEntry).get!.vproof = none := by simpa using ha
        have hv : AbstractEphemeralLog.ValidContextInterrupt ctx := by
          have hl := hlc
          unfold LogContextStep at hl
          rw [htb] at hl
          exact (hl ⟨hil, his⟩).2.2
        have hf := stepNode_viewProof_filter pcall0 cparams crypto codec st
          tr (some q) id n hinv hint (honestQuery_some st tr q) ⟨hil, hnode⟩
          hinv.1 hm0 (by rw [htb]; trivial) (by rw [htb]; exact ⟨hil, his⟩) rfl
          (by rw [htb]; exact hv)
        simp only [htb] at hf
        rw [ha']
        generalize (node1 theEntry).get!.vproof = V at hf ⊢
        rcases V with _ | ⟨pf, v, c⟩
        · simp
        · have := hf.2 ⟨by simpa using ha, rfl⟩
          simp only [Option.get!_some] at this
          simp only [Option.map_some, Option.isSome_some, Option.get!_some,
            true_and, this.1, ↓reduceIte]
          exact this.2
    ·
      simp only [AbstractEphemeralLog.nextNodeLocal]
      rw [hW.2]
      have hmk : ∀ k, Dafny.IMap.Mem n k ∧ Dafny.IMap.Mem node1 k := by
        intro k
        have :=
          (stepNode_prepare pcall0 cparams crypto codec st tr (some q) id n k
          hinv hint (honestQuery_some st tr q) ⟨hil, hnode⟩ hinv.1 (hmn k)).1
        exact ⟨hmn k, this⟩
      have hp1 : (interpretNodeAt node1).pcert = nodePrepare node1 := rfl
      have hp0 : (interpretNodeAt n).pcert = nodePrepare n := rfl
      rw [hp1, hp0]
      by_cases hw : (nodePrepare node1).isSome
      · have hcert : (interpretPrivateCall pcall0 codec).certx
            (ProofBuilder.semiInterpretStateExtra codec
              interpretExtra interpretNode
              st).extra.priv (nodePrepare node1).get!.1 =
                some (nodePrepare node1).get!.2 := by
          show interpretCertValue pcall0 codec (interpretPrivate st) _ = _
          obtain ⟨k, -, -, hk⟩ :=
            nodePrepare_at node1 0 EphemeralLogAPI.logWindow
            (fun k => (hmk k).2) hw
          have hk' : (node1 k).get!.pcert = nodePrepare node1 := hk
          rw [← hk']
          rw [← hk'] at hw
          by_cases heq : (node1 k).get!.pcert = (n k).get!.pcert
          · have := hpc id k
            have hst : st.nodes[id]!.get! = n := by rw [hnode]; rfl
            simp only [PrepareCertifiedAt, hst] at this
            rw [heq] at hw ⊢
            exact this ⟨hil, his, (hmk k).1, hw⟩
          · have := stepNode_prepare_certified pcall0 cparams crypto codec st tr
              (some q) id n k hint (honestQuery_some st tr q) hinv
              (by rw [htb]) ⟨hil, his, by rw [hnode]; rfl⟩ rfl
              (by simp only [htb]; simp only [htb] at hqyp; exact hqyp)
            exact (this.2.2 heq).2
        simp only [hw, hcert, and_self, ↓reduceIte]
      · have h0 := nodePrepare_step n node1 hmk
          (fun k => (stepNode_prepare pcall0 cparams crypto
          codec st tr (some q) id n k hinv hint (honestQuery_some st tr q)
            ⟨hil, hnode⟩ hinv.1 (hmn k)).2) (by simpa using hw)
        simp only [hw, Bool.false_eq_true, false_and, ↓reduceIte]
        simp only [Option.isNone_iff_eq_none] at h0
        simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
            Option.isNone_iff_eq_none] at hw
        rw [hw, h0]
    all_goals
      have hX : AbstractEphemeralLog.ValidContextExtra
          (ProofBuilder.semiInterpretStateExtra codec
          interpretExtra interpretNode st).extra ctx.unseal_ := by
        have hl := hlc
        unfold LogContextStep at hl
        rw [htb] at hl
        exact (hl ⟨hil, his⟩).2.1
      have hcr := commit_readings_step_aux pcall0 crypto codec aparams st tr
        (some q) id n hinv hint (honestQuery_some st tr q)
        (by rw [htb]) ⟨hil, hnode⟩ rfl
          (by simp only [htb]; simp only [htb] at hqyp; exact hqyp)
        (by simp only [htb]; exact hX)
      have hlr := logNode_commit_readings pcall0 crypto codec st tr
        (interpretTransition pcall0 cparams crypto codec st tr (some q))
          (interpretNodeAt n) id ctx l htb
      simp only at hcr hlr
      rw [htb] at hlr
    · exact hcr.1.trans hlr.1.symm
    · exact hcr.2.1.trans hlr.2.1.symm
    · exact hcr.2.2.trans hlr.2.2.symm

end EphemeralLogRestriction
