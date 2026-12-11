import Lib4.SlotMultiview.Guards
import Lib4.EphemeralBroadcast.Guards
import Framework.Link.Spec
import Lib4.Pbft3.SlotMultiviewImplementation
import Lib4.SlotMultiview.Spec

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace SlotMultiviewRestriction

abbrev ExtraState (P : Type) :=
    Nat → Option (AbstractEphemeralBroadcast.ExtraState P)

abbrev Node := Nat → Option AbstractEphemeralBroadcast.Node

abbrev State (P : Type) := ProofBuilder.AbstractState (ExtraState P) Node

abbrev ExtraTransition (P : Type) :=
    Nat → AbstractEphemeralBroadcast.ExtraTransition P

abbrev Context := JoinProgram.MapContext Nat EphemeralBroadcastAPI.Context

abbrev Transition (P Nonce : Type) :=
  AbstractNetwork.Transition SlotMultiviewAPI.Context Nonce (ExtraTransition P)

abbrev Query := ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query

abbrev Task := Nat × AbstractEphemeralBroadcast.Task

abbrev Message (M : Type) := Nat × M

abbrev sig (PC P M : Type) :
    ProofBuilder.Sig SlotMultiviewAPI.Parameters PC M :=
  .mk (ExtraState P) (ExtraTransition P) Node Context Query Task

abbrev Vertex (PC P M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P M) Nonce

abbrev PrePrivateCall (M P : Type) :=
    Codec.Bytes M → AbstractEphemeralBroadcast.PrivateCall P

structure Private (P : Type) where
  extra : ExtraState P
  nodes : List (Option Node)

abbrev Edge (P M Nonce : Type) :=
  ProofBuilder.AbstractEdge (ExtraState P)
    (AbstractSlotMultiview.ExtraState (Private P))
    (ExtraTransition P)
    (AbstractSlotMultiview.ExtraTransition (Private P))
    Node
    AbstractSlotMultiview.Node
    M
    Query
    SlotMultiviewAPI.Context
    Nonce
    Task
    AbstractSlotMultiview.Task
    (Nat × Nat)

def interpretPrivate {P : Type} (st : State P) : Private P :=
  { extra := st.extra, nodes := st.nodes }

def pCallAt {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M))
    (e : Nat) : AbstractEphemeralBroadcast.PrivateCall P :=
  pcall0 (JoinProgram.codecAt codec e)

def privCertAt {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P) (epoch : Nat)
    (kind : Nat) (cert : ValueCertificate) : Option ViewValue :=
  if h : ¬ Dafny.IMap.Mem priv.extra epoch then
    none
  else if kind = 0 then
    (pCallAt pcall0 codec epoch).certx
        (Dafny.IMap.get priv.extra epoch (not_not.1 h)).priv cert
  else
    (pCallAt pcall0 codec epoch).ccertx
        (Dafny.IMap.get priv.extra epoch (not_not.1 h)).priv cert

def implCC (qy : Query) (epoch : Nat) (kind : Nat) (cert : ValueCertificate) :
    Option ViewValue :=
  SlotMultiviewImplementation.checkCertAt qy epoch kind cert ()

def privCC {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P) (epoch : Nat)
    (kind : Nat) (cert : ValueCertificate) : Option ViewValue :=
  privCertAt pcall0 codec priv epoch kind cert

def privUnsealAt {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P)
    (checks : SlotMultiviewAPI.Checks) (epoch : Nat)
    (pay : ViewProof) : SlotMultiviewAPI.Unsealed :=
  SlotMultiviewAPI.epochUnseal (privCC pcall0 codec priv) checks epoch pay

def privUnsealQ {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P)
    (checks : SlotMultiviewAPI.Checks) (epoch : Nat) : PreprepareAPI.UnsealQ :=
  fun (pay : ViewProof) => fun () =>
    privUnsealAt pcall0 codec priv checks epoch pay

def privateUnseal {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P)
    (checks : SlotMultiviewAPI.Checks) (epoch : Nat)
    (pf : ViewProof) : SlotMultiviewAPI.Unsealed :=
  privUnsealAt pcall0 codec priv checks epoch pf

def nodesAt {P : Type} (priv : Private P) (e : Nat) :
    List (Option AbstractEphemeralBroadcast.Node) :=
  ProofBuilder.nodesOverNat priv.nodes e

noncomputable def csend {P : Type} (priv : Private P) (e : Nat) :
    Option ViewValue :=
  AbstractEphemeralBroadcast.computeCommitSend (nodesAt priv e)

noncomputable def commitOf {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (checks : SlotMultiviewAPI.Checks)
    (priv : Private P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewValue :=
  match codec.dec msg with
  | none => none
  | some ores =>
    if h : Dafny.IMap.Mem priv.extra ores.1 ∧
        (id < priv.nodes.length ∧ priv.nodes[id]!.isSome = true ∧
          Dafny.IMap.Mem priv.nodes[id]!.get! ores.1) then
      let e := ores.1
      let u := privUnsealQ pcall0 codec priv checks e
      let csend := SlotMultiviewRestriction.csend priv e
      if AbstractEphemeralBroadcast.CommitReceiveTransitionOk
          (JoinProgram.codecAt codec e) u
          (pCallAt pcall0 codec e) csend priv.nodes.length
          (Dafny.IMap.get priv.extra e h.1).priv
          (Dafny.IMap.get priv.nodes[id]!.get! e h.2.2.2) id
            (Runtime.Event.message msg sigs) then
        csend
      else
        none
    else
      none

noncomputable def privateCommit {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (checks : SlotMultiviewAPI.Checks)
    (priv : Private P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewValue :=
  commitOf pcall0 codec checks priv id msg sigs

def privateVproof {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (checks : SlotMultiviewAPI.Checks)
    (priv : Private P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option (Nat × ViewProof) :=
  none

noncomputable def privateCertified {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P) (epoch : Nat) :
    Option ViewValue :=
  csend priv epoch

def privateCertx {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P) (epoch : Nat)
    (kind : Nat) (cert : ValueCertificate) : Option ViewValue :=
  privCertAt pcall0 codec priv epoch kind cert

def enteredOf {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (checks : SlotMultiviewAPI.Checks)
    (priv : Private P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option (Nat × ViewProof) :=
  match codec.dec msg with
  | none => none
  | some ores =>
    if h : Dafny.IMap.Mem priv.extra ores.1 ∧
        (id < priv.nodes.length ∧ priv.nodes[id]!.isSome = true ∧
          Dafny.IMap.Mem priv.nodes[id]!.get! ores.1) then
      let e := ores.1
      let u := privUnsealQ pcall0 codec priv checks e
      let pcall := pCallAt pcall0 codec e
      let vp :=
          pcall.vproof u (Dafny.IMap.get priv.extra e h.1).priv id msg sigs
      let pp :=
          pcall.pproof u (Dafny.IMap.get priv.extra e h.1).priv id msg sigs
      if (Dafny.IMap.get priv.nodes[id]!.get! e h.2.2.2).vproof.isNone = true ∧
          vp.isSome = true ∧ (u vp.get! ()).isSome = true then
        some (e, vp.get!)
      else if (Dafny.IMap.get priv.nodes[id]!.get! e h.2.2.2).vproof.isNone =
            true ∧
          pp.isSome = true ∧ (u pp.get! ()).isSome = true then
        some (e, pp.get!)
      else
        none
    else
      none

def privateEntered {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (checks : SlotMultiviewAPI.Checks)
    (priv : Private P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option (Nat × ViewProof) :=
  enteredOf pcall0 codec checks priv id msg sigs

noncomputable def interpretPrivateCall {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M)) :
    AbstractSlotMultiview.PrivateCall (Private P) :=
  { unseal_ := privateUnseal pcall0 codec,
    commit := privateCommit pcall0 codec,
    vproof := privateVproof pcall0 codec,
    certified := privateCertified pcall0 codec,
    certx := privateCertx pcall0 codec,
    entered := privateEntered pcall0 codec }

def CertifiedAt {P : Type} (priv : Private P) (w : Nat) : Prop :=
  (csend priv w).isSome = true

noncomputable def leastCertifiedFrom {P : Type} (priv : Private P)
    (i : Nat) (w : Nat) (h : i ≤ w ∧ CertifiedAt priv w) : Nat :=
  if hc : CertifiedAt priv i then
    i
  else
    leastCertifiedFrom priv (i + 1) w ⟨by
      rcases Nat.lt_or_eq_of_le h.1 with h1 | h1
      · omega
      · subst h1; exact absurd h.2 hc, h.2⟩
termination_by w - i
decreasing_by
  rcases Nat.lt_or_eq_of_le h.1 with h1 | h1
  · omega
  · subst h1; exact absurd h.2 hc

theorem leastCertifiedFrom_spec {P : Type} (priv : Private P)
    (i : Nat) (w : Nat) (h : i ≤ w ∧ CertifiedAt priv w) :
    let r := leastCertifiedFrom priv i w h
    (i ≤ r ∧ r ≤ w ∧ CertifiedAt priv r) ∧
    (∀ j : Nat, i ≤ j ∧ j < r → ¬ CertifiedAt priv j) := by
  intro r
  suffices H : ∀ n i (h : i ≤ w ∧ CertifiedAt priv w), w - i = n →
      (i ≤ leastCertifiedFrom priv i w h ∧ leastCertifiedFrom priv i w h ≤ w ∧
        CertifiedAt priv (leastCertifiedFrom priv i w h)) ∧
      (∀ j : Nat, i ≤ j ∧ j < leastCertifiedFrom priv i w h →
          ¬ CertifiedAt priv j) from
    H _ i h rfl
  intro n
  induction n with
  | zero =>
    intro i h hn
    have hi : i = w := by omega
    subst hi
    rw [leastCertifiedFrom]
    split
    · exact ⟨⟨le_refl _, le_refl _, h.2⟩, fun j hj => by omega⟩
    · rename_i hc; exact absurd h.2 hc
  | succ n ih =>
    intro i h hn
    rw [leastCertifiedFrom]
    split
    next hc => exact ⟨⟨le_refl _, h.1, hc⟩, fun j hj => by omega⟩
    next hc =>
      have hiw : i + 1 ≤ w := by
        rcases Nat.lt_or_eq_of_le h.1 with h1 | h1
        · omega
        · subst h1; exact absurd h.2 hc
      obtain ⟨⟨a1, a2, a3⟩, a4⟩ := ih (i + 1) ⟨hiw, h.2⟩ (by omega)
      refine ⟨⟨by omega, a2, a3⟩, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le hj.1 with h1 | h1
      · exact a4 j ⟨h1, hj.2⟩
      · subst h1; exact hc

noncomputable def depOf {P : Type} (priv : Private P) : Option Nat :=
  if h : ∃ w : Nat, CertifiedAt priv w then
    some (leastCertifiedFrom priv 0 (Classical.choose h)
      ⟨Nat.zero_le _, Classical.choose_spec h⟩)
  else
    none

noncomputable def decidedOf {P : Type} (priv : Private P) : Option ViewValue :=
  let dep := depOf priv
  if dep.isSome = true then csend priv dep.get! else none

def EnteredAt (node : Node) (e : Nat) : Prop :=
  ∃ h : Dafny.IMap.Mem node e, (Dafny.IMap.get node e h).vproof.isSome = true

noncomputable def leastEnteredFrom (node : Node) (i : Nat) (w : Nat)
    (h : i ≤ w ∧ EnteredAt node w) : Nat :=
  if hc : EnteredAt node i then
    i
  else
    leastEnteredFrom node (i + 1) w ⟨by
      rcases Nat.lt_or_eq_of_le h.1 with h1 | h1
      · omega
      · subst h1; exact absurd h.2 hc, h.2⟩
termination_by w - i
decreasing_by
  rcases Nat.lt_or_eq_of_le h.1 with h1 | h1
  · omega
  · subst h1; exact absurd h.2 hc

theorem leastEnteredFrom_spec (node : Node) (i : Nat) (w : Nat)
    (h : i ≤ w ∧ EnteredAt node w) :
    let r := leastEnteredFrom node i w h
    (i ≤ r ∧ r ≤ w ∧ EnteredAt node r) ∧
    (∀ j : Nat, i ≤ j ∧ j < r → ¬ EnteredAt node j) := by
  intro r
  suffices H : ∀ n i (h : i ≤ w ∧ EnteredAt node w), w - i = n →
      (i ≤ leastEnteredFrom node i w h ∧ leastEnteredFrom node i w h ≤ w ∧
        EnteredAt node (leastEnteredFrom node i w h)) ∧
      (∀ j : Nat, i ≤ j ∧ j < leastEnteredFrom node i w h → ¬ EnteredAt node j)
        from
    H _ i h rfl
  intro n
  induction n with
  | zero =>
    intro i h hn
    have hi : i = w := by omega
    subst hi
    rw [leastEnteredFrom]
    split
    · exact ⟨⟨le_refl _, le_refl _, h.2⟩, fun j hj => by omega⟩
    · rename_i hc; exact absurd h.2 hc
  | succ n ih =>
    intro i h hn
    rw [leastEnteredFrom]
    split
    next hc => exact ⟨⟨le_refl _, h.1, hc⟩, fun j hj => by omega⟩
    next hc =>
      have hiw : i + 1 ≤ w := by
        rcases Nat.lt_or_eq_of_le h.1 with h1 | h1
        · omega
        · subst h1; exact absurd h.2 hc
      obtain ⟨⟨a1, a2, a3⟩, a4⟩ := ih (i + 1) ⟨hiw, h.2⟩ (by omega)
      refine ⟨⟨by omega, a2, a3⟩, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le hj.1 with h1 | h1
      · exact a4 j ⟨h1, hj.2⟩
      · subst h1; exact hc

noncomputable def vproofOf (node : Node) : Option (Nat × ViewProof) :=
  if h : ∃ w : Nat, EnteredAt node w then
    let e := leastEnteredFrom node 0 (Classical.choose h)
        ⟨Nat.zero_le _, Classical.choose_spec h⟩
    some (e, (node e).get!.vproof.get!.1)
  else
    none

def CommittedAt (node : Node) (e : Nat) : Prop :=
  ∃ h : Dafny.IMap.Mem node e, (Dafny.IMap.get node e h).ccert.isSome = true

noncomputable def leastCommittedFrom (node : Node) (i : Nat) (w : Nat)
    (h : i ≤ w ∧ CommittedAt node w) : Nat :=
  if hc : CommittedAt node i then
    i
  else
    leastCommittedFrom node (i + 1) w ⟨by
      rcases Nat.lt_or_eq_of_le h.1 with h1 | h1
      · omega
      · subst h1; exact absurd h.2 hc, h.2⟩
termination_by w - i
decreasing_by
  rcases Nat.lt_or_eq_of_le h.1 with h1 | h1
  · omega
  · subst h1; exact absurd h.2 hc

theorem leastCommittedFrom_spec (node : Node) (i : Nat) (w : Nat)
    (h : i ≤ w ∧ CommittedAt node w) :
    let r := leastCommittedFrom node i w h
    (i ≤ r ∧ r ≤ w ∧ CommittedAt node r) ∧
    (∀ j : Nat, i ≤ j ∧ j < r → ¬ CommittedAt node j) := by
  intro r
  suffices H : ∀ n i (h : i ≤ w ∧ CommittedAt node w), w - i = n →
      (i ≤ leastCommittedFrom node i w h ∧ leastCommittedFrom node i w h ≤ w ∧
        CommittedAt node (leastCommittedFrom node i w h)) ∧
      (∀ j : Nat, i ≤ j ∧ j < leastCommittedFrom node i w h →
          ¬ CommittedAt node j) from
    H _ i h rfl
  intro n
  induction n with
  | zero =>
    intro i h hn
    have hi : i = w := by omega
    subst hi
    rw [leastCommittedFrom]
    split
    · exact ⟨⟨le_refl _, le_refl _, h.2⟩, fun j hj => by omega⟩
    · rename_i hc; exact absurd h.2 hc
  | succ n ih =>
    intro i h hn
    rw [leastCommittedFrom]
    split
    next hc => exact ⟨⟨le_refl _, h.1, hc⟩, fun j hj => by omega⟩
    next hc =>
      have hiw : i + 1 ≤ w := by
        rcases Nat.lt_or_eq_of_le h.1 with h1 | h1
        · omega
        · subst h1; exact absurd h.2 hc
      obtain ⟨⟨a1, a2, a3⟩, a4⟩ := ih (i + 1) ⟨hiw, h.2⟩ (by omega)
      refine ⟨⟨by omega, a2, a3⟩, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le hj.1 with h1 | h1
      · exact a4 j ⟨h1, hj.2⟩
      · subst h1; exact hc

noncomputable def ccertOf (node : Node) : Option ViewValue :=
  if h : ∃ w : Nat, CommittedAt node w then
    let e := leastCommittedFrom node 0 (Classical.choose h)
      ⟨Nat.zero_le _, Classical.choose_spec h⟩
    some (node e).get!.ccert.get!.2
  else
    none

def EpochsInState {P : Type} (extra : ExtraState P) : Prop :=
  ∀ e : Nat, Dafny.IMap.Mem extra e

def EpochsInNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (e : Nat), id < nodes.length ∧
    nodes[id]!.isSome = true → Dafny.IMap.Mem nodes[id]!.get! e

def FlagsEntered (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (e : Nat), id < nodes.length ∧ nodes[id]!.isSome = true →
    ∀ h : Dafny.IMap.Mem nodes[id]!.get! e,
      (Dafny.IMap.get nodes[id]!.get! e h).pcert.isSome = true →
        (Dafny.IMap.get nodes[id]!.get! e h).vproof.isSome = true

def ParamsInv {P : Type} (extra : ExtraState P) : Prop :=
  ∀ (e : Nat) (h : Dafny.IMap.Mem extra e),
    ∃ h0 : Dafny.IMap.Mem extra 0, (Dafny.IMap.get extra e h).params =
        ({ leader0 := (Dafny.IMap.get extra 0 h0).params.leader0, view := e } :
          AbstractEphemeralBroadcast.Parameters)

def interpretParams {P : Type} (st : State P) :
    AbstractSlotMultiview.Parameters :=
  if h : Dafny.IMap.Mem st.extra 0 then
    { leader0 := (Dafny.IMap.get st.extra 0 h).params.leader0 }
  else
    { leader0 := 0 }

def LeaderOk {P : Type} (st : State P) (e : Nat) : Prop :=
  let l := AbstractSlotMultiview.leader (interpretParams st) st.nodes.length e
  l < st.nodes.length ∧ st.nodes[l]!.isSome = true

def RoundLeaderRetired {P : Type} (st : State P) (e : Nat) : Prop :=
  let l := AbstractSlotMultiview.leader (interpretParams st) st.nodes.length e
  l < st.nodes.length ∧ st.nodes[l]!.isSome = true ∧
    ∃ h : Dafny.IMap.Mem st.nodes[l]!.get! e,
      (Dafny.IMap.get st.nodes[l]!.get! e h).retired = true

def RoundLeaderOk {P : Type} (st : State P) (e : Nat) : Prop :=
  LeaderOk st e ∧ ¬ RoundLeaderRetired st e

def HonestSendsProven {P : Type} (st : State P) : Prop :=
  ∀ (e : Nat) (h : Dafny.IMap.Mem st.extra e),
    RoundLeaderOk st e ∧ (Dafny.IMap.get st.extra e h).send.isSome = true →
      (Dafny.IMap.get st.extra e h).send.get!.2.isSome = true

def InvarAt {P : Type} (st : State P) : Prop :=
  EpochsInState st.extra ∧
  EpochsInNodes st.nodes ∧
  ParamsInv st.extra

def HonestAt {P : Type} (st : State P) (id : NodeID) : Prop :=
  id < st.nodes.length ∧ st.nodes[id]!.isSome = true

def FlagIsProposalAt {P : Type} (st : State P) (id : NodeID) (e : Nat) : Prop :=
  HonestAt st id →
    ∀ (he : Dafny.IMap.Mem st.extra e)
      (hn : Dafny.IMap.Mem st.nodes[id]!.get! e),
      ((Dafny.IMap.get st.nodes[id]!.get! e hn).pcert.isSome = true →
        (Dafny.IMap.get st.extra e he).send.isSome = true ∧
        (Dafny.IMap.get st.nodes[id]!.get! e hn).pcert.get!.2 =
          (Dafny.IMap.get st.extra e he).send.get!.1) ∧
      ((Dafny.IMap.get st.nodes[id]!.get! e hn).cvote.isSome = true →
        (Dafny.IMap.get st.extra e he).send.isSome = true ∧
        (Dafny.IMap.get st.nodes[id]!.get! e hn).cvote.get! =
          (Dafny.IMap.get st.extra e he).send.get!.1)

def FlagsAreProposals {P : Type} (st : State P) : Prop :=
  ∀ (id : NodeID) (e : Nat), FlagIsProposalAt st id e

def CommitCertifiedAt {P : Type} (st : State P) (id : NodeID)
    (e : Nat) : Prop :=
  HonestAt st id →
    ∀ hn : Dafny.IMap.Mem st.nodes[id]!.get! e,
      (Dafny.IMap.get st.nodes[id]!.get! e hn).ccert.isSome = true →
        SlotMultiviewRestriction.csend (interpretPrivate st) e =
          some (Dafny.IMap.get st.nodes[id]!.get! e hn).ccert.get!.2

def CommitsCertified {P : Type} (st : State P) : Prop :=
  ∀ (id : NodeID) (e : Nat), CommitCertifiedAt st id e

def CsendsAgreeAt {P : Type} (priv : Private P) (w w' : Nat) : Prop :=
  (csend priv w).isSome = true ∧ (csend priv w').isSome = true →
    csend priv w = csend priv w'

def CsendsAgree {P : Type} (priv : Private P) : Prop :=
  ∀ w w' : Nat, CsendsAgreeAt priv w w'

noncomputable def sentOf {P : Type} (st : State P) (e : Nat) :
    Option ViewValue :=
  if h : Dafny.IMap.Mem st.extra e then
    if RoundLeaderOk st e ∧
        (Dafny.IMap.get st.extra e h).send.isSome = true then
      some (Dafny.IMap.get st.extra e h).send.get!.1
    else
      none
  else
    none

def CommitsEntered (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (e : Nat), id < nodes.length ∧ nodes[id]!.isSome = true →
    ∀ h : Dafny.IMap.Mem nodes[id]!.get! e,
      (Dafny.IMap.get nodes[id]!.get! e h).ccert.isSome = true →
        (Dafny.IMap.get nodes[id]!.get! e h).vproof.isSome = true

def RoundsRetirementOk (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (e : Nat), id < nodes.length ∧ nodes[id]!.isSome = true →
    ∀ h : Dafny.IMap.Mem nodes[id]!.get! e,
      AbstractEphemeralBroadcast.CvoteIsFlagAt
        (Dafny.IMap.get nodes[id]!.get! e h)

noncomputable def PI {P : Type} (st : State P) : Prop :=
  FlagsAreProposals st ∧
  CommitsCertified st ∧
  CsendsAgree (interpretPrivate st) ∧
  CommitsEntered st.nodes ∧
  FlagsEntered st.nodes ∧
  HonestSendsProven st ∧
  RoundsRetirementOk st.nodes

def Invar {P Message Nonce : Type} (pcall0 : PrePrivateCall Message P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Nat × Message))
    (st : State P) : Prop :=
  InvarAt st ∧ PI st

def valsOf {P : Type} (extra : ExtraState P) : Set ProtocolDefinitions.Value :=
  {v | ∃ (e : Nat) (h : Dafny.IMap.Mem extra e),
    (Dafny.IMap.get extra e h).send.isSome = true ∧
    (Dafny.IMap.get extra e h).send.get!.1 = some v}

def HeldAtNode (n : AbstractEphemeralBroadcast.Node)
    (p : Nat × ViewProof × ViewValue) : Prop :=
  (n.vproof.isSome = true ∧ n.vproof.get!.1 = p.2.1 ∧
      n.vproof.get!.2.1 = p.2.2) ∨
  (n.precv = some (p.2.2, p.2.1))

def HeldAt {P : Type} (st : State P) (p : Nat × ViewProof × ViewValue) : Prop :=
  (∃ h : Dafny.IMap.Mem st.extra p.1,
    (Dafny.IMap.get st.extra p.1 h).send = some (p.2.2, some p.2.1)) ∨
  (∃ id : NodeID, HonestAt st id ∧
    ∃ h : Dafny.IMap.Mem st.nodes[id]!.get! p.1,
      HeldAtNode (Dafny.IMap.get st.nodes[id]!.get! p.1 h) p)

def pfsOf {P : Type} (st : State P) : Set (Nat × ViewProof × ViewValue) :=
  {p | HeldAt st p}

def flagsOf (node : Node) : Set (Nat × ViewValue) :=
  {(e, v) : Nat × ViewValue |
    ∃ h : Dafny.IMap.Mem node e, (Dafny.IMap.get node e h).cvote = some v}

def propsOf {P : Type} (extra : ExtraState P) : Set (Nat × ViewValue) :=
  {(e, v) : Nat × ViewValue |
    ∃ h : Dafny.IMap.Mem extra e,
      (Dafny.IMap.get extra e h).send.isSome = true ∧
        (Dafny.IMap.get extra e h).send.get!.1 = v}

def unstableOf {P : Type} (extra : ExtraState P) : Set Nat :=
  {e | ∃ h : Dafny.IMap.Mem extra e, (Dafny.IMap.get extra e h).pstable = false}

def deadlinesOf {P : Type} (extra : ExtraState P) (e : Nat) : Option Time :=
  if h : Dafny.IMap.Mem extra e then
    if (Dafny.IMap.get extra e h).deadline.isSome = true then
      some (Dafny.IMap.get extra e h).deadline.get!
    else
      none
  else
    none

def enteredOfNode (node : Node) : Set Nat :=
  {e | EnteredAt node e}

noncomputable def interpretExtraAt {P : Type} (st : State P) :
    AbstractSlotMultiview.ExtraState (Private P) :=
  let priv := interpretPrivate st
  { params := interpretParams st,
    priv := priv,
    decided := decidedOf priv,
    pfs := pfsOf st,
    sent := sentOf st,
    unstable := unstableOf st.extra,
    deadlines := deadlinesOf st.extra,
    props := propsOf st.extra }

noncomputable def interpretExtra {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) : AbstractSlotMultiview.ExtraState (Private P) :=
  interpretExtraAt st

def RetiredOf (node : Node) : Prop :=
  ∃ (e : Nat) (h : Dafny.IMap.Mem node e), (Dafny.IMap.get node e h).retired =
    true

noncomputable def interpretNodeAt (node : Node) : AbstractSlotMultiview.Node :=
  { vproof := vproofOf node, ccert := ccertOf node, flags := flagsOf node,
    entered := enteredOfNode node, retired := decide (RetiredOf node) }

def DestRetired {P Nonce : Type} (st' : State P) (tr : Transition P Nonce) :
    Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
        RetiredOf st'.nodes[dest]!.get!
  | .global _ => False

noncomputable def interpretNode {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (node : Node) : AbstractSlotMultiview.Node :=
  interpretNodeAt node

noncomputable def simVertex {M P Nonce : Type} :
    Vertex (PrePrivateCall M P) P (Message M) Nonce :=
  ProofBuilder.treeOverNatVertex SlotMultiviewImplementation.pp
    (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce))

noncomputable def simRtr {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query) :
    AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
  let vx := simVertex (M := M) (P := P) (Nonce := Nonce)
  let brtr :=
    ProofBuilder.restrictTransition SlotMultiviewImplementation.context crypto
    codec vx.ctx0 qy tr.base
  { base := brtr, abs := tr.abs }

noncomputable def simNext {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) : State P :=
  let vx := simVertex (M := M) (P := P) (Nonce := Nonce)
  let rtr := simRtr pcall0 cparams crypto codec tr qy
  ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
    (vx.node' crypto codec pcall0) st rtr

def epochSt {P : Type} (st : State P) (e : Nat)
    (h : Dafny.IMap.Mem st.extra e) : AbstractEphemeralBroadcast.State P :=
  ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra e h,
      ProofBuilder.nodesOverNat st.nodes e⟩

noncomputable def epochTr {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat) :
    AbstractEphemeralBroadcast.Transition P Nonce :=
  let ctx0 := ProofBuilder.treeOverNatContext0
    (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
      (Nonce := Nonce))
  let rtr := simRtr pcall0 cparams crypto codec tr qy
  let rtr0 := ProofBuilder.wrapTransition crypto codec ctx0 st rtr.base
  JoinNetwork.transitionAt codec { base := rtr0, abs := rtr.abs } e

noncomputable def destVproof {P Nonce : Type} (st' : State P)
    (tr : Transition P Nonce) : Option (Nat × ViewProof) :=
  match tr.base with
  | .local_ dest _ _ =>
      if HonestAt st' dest then vproofOf st'.nodes[dest]!.get! else none
  | .global _ => none

def destEntered {P Nonce : Type} (st' : State P) (tr : Transition P Nonce) :
    Set Nat :=
  match tr.base with
  | .local_ dest _ _ =>
      if HonestAt st' dest then enteredOfNode st'.nodes[dest]!.get! else ∅
  | .global _ => ∅

def destFlags {P Nonce : Type} (st' : State P) (tr : Transition P Nonce) :
    Set (Nat × ViewValue) :=
  match tr.base with
  | .local_ dest _ _ =>
      if HonestAt st' dest then flagsOf st'.nodes[dest]!.get! else ∅
  | .global _ => ∅

noncomputable def destCcertReset {P Nonce : Type} (st' : State P)
    (tr : Transition P Nonce) : Bool :=
  match tr.base with
  | .local_ dest _ _ =>
      if HonestAt st' dest then (ccertOf st'.nodes[dest]!.get!).isNone else true
  | .global _ => true

noncomputable def interpretTransition {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    AbstractSlotMultiview.ExtraTransition (Private P) :=
  let st' := simNext pcall0 cparams crypto codec st tr qy
  let e' := interpretExtraAt st'
  { priv := e'.priv,
    pfs := e'.pfs,
    flags := destFlags st' tr,
    vproof := destVproof st' tr,
    ccertReset := destCcertReset st' tr,
    entered := destEntered st' tr,
    unstable := e'.unstable,
    deadlines := e'.deadlines,
    retired := decide (DestRetired st' tr),
    sent := e'.sent,
    props := e'.props }

def measure_ {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractSlotMultiview.Task)
    (st : State P) : (Nat × Nat) × ProofBuilder.AbstractTask Task :=
  ((0, 0), ProofBuilder.AbstractTask.stabilizeF)

noncomputable def refinement {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) : Edge P (Message M) Nonce :=
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition pcall0 cparams,
    measure := measure_,
    Invar := Invar pcall0 }

noncomputable def Traverses {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Nat × M))
    (aparams : List (Option SlotMultiviewAPI.Parameters)) : Prop :=
  let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
    (Nonce := Nonce)
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall0 aparams crypto)
    SlotMultiviewImplementation.context
    SlotMultiviewImplementation.interface cparams aparams
    (ProofBuilder.treeOverNatVertex SlotMultiviewImplementation.pp spec) pcall0
    AbstractSlotMultiview.spec (interpretPrivateCall pcall0)
    (ProofBuilder.treeOverNatContextStep spec
      AbstractEphemeralBroadcast.contextStep)
    AbstractSlotMultiview.contextStep

def HonestDest {P Nonce : Type} (st : State P) (tr : Transition P Nonce) :
    Prop :=
  match tr.base with
  | .local_ dest _ _ => HonestAt st dest
  | .global _ => False

def QueryMatchesDest {P Nonce : Type} (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) : Prop :=
  match tr.base with
  | .local_ _ _ _ => (qy.isSome = true ↔ HonestDest st tr)
  | .global _ => True

def ReachesAt {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query) (e : Nat) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    (match l with | .timeout _ => True | _ => False) ∨
    (match l with
     | .message _ _ msg _ =>
         (match codec.dec msg with | some m => m.1 = e | none => False)
     | _ => False) ∨
    (qy.isSome = true ∧ (match l with | .interrupt => True | _ => False) ∧
      (match ctx.interrupt () with | .propose _ _ => True | .noop => False) ∧
      e = ctx.epoch)
  | .global _ => False

def RetiringStep {P Nonce : Type} (st : State P) (tr : Transition P Nonce) :
    Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    ctx.retire = true ∧ (match l with | .timeout t => t ≤ st.time | _ => True)
  | .global _ => False

def RetiresAt {M P Nonce : Type} (st : State P)
    (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query) (e : Nat) : Prop :=
  ReachesAt codec tr qy e ∧ RetiringStep st tr

def RetireOkAt {P Nonce : Type} (st : State P) (tr : Transition P Nonce) :
    Prop :=
  match tr.base with
  | .local_ dest ctx _ => HonestAt st dest ∧ RetiredOf st.nodes[dest]!.get! →
      ctx.retire = true
  | .global _ => True

noncomputable def epochCtxAt {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query) (e : Nat) :
    EphemeralBroadcastAPI.Context :=
  let ctx0 := ProofBuilder.overNatContext0
    (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
      (Nonce := Nonce))
  match tr.base with
  | .local_ _ ctx _ =>
    match qy with
    | some q => SlotMultiviewImplementation.contextMap q ctx e
    | none => ctx0 e
  | .global _ =>
    ctx0 e

noncomputable def epochBaseAt {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query) (e : Nat) :
    EnumeratedNetwork.Transition EphemeralBroadcastAPI.Context Nonce :=
  let kctx := epochCtxAt (M := M) pcall0 cparams crypto codec tr qy e
  match tr.base with
  | .local_ dest ctx l =>
    match l with
    | .timeout time => .local_ dest kctx (.timeout time)
    | .message _ _ msg _ =>
      match codec.dec msg with
      | some m => if m.1 = e then .local_ dest kctx l else .global .noop
      | none => .global .noop
    | .interrupt =>
      if qy.isSome = true ∧ (match ctx.interrupt
              () with | .propose _ _ => True | .noop => False) ∧
          e = ctx.epoch then
        .local_ dest kctx .interrupt
      else
        .global .noop
  | .global _ =>
    .global .noop

noncomputable def epochExtraNext {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h : Dafny.IMap.Mem st.extra e) : AbstractEphemeralBroadcast.ExtraState P :=
  let trk := epochTr pcall0 cparams crypto codec st tr qy e
  match trk.base with
  | .global .noop => Dafny.IMap.get st.extra e h
  | _ => AbstractEphemeralBroadcast.nextBase
      (pcall0 (JoinProgram.codecAt codec e)) crypto
      (JoinProgram.codecAt codec e) (epochSt st e h) trk

noncomputable def FrozenTick {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) : Prop :=
  (match tr.base with | .global .tick => True | _ => False) ∧
  ¬ (simVertex (P := P) (M := M) (Nonce := Nonce)).Tickp st

noncomputable def epochNodeNext {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (n : AbstractEphemeralBroadcast.Node) (e : Nat)
    (h : Dafny.IMap.Mem st.extra e) : AbstractEphemeralBroadcast.Node :=
  let trk := epochTr pcall0 cparams crypto codec st tr qy e
  match trk.base with
  | .global .noop => n
  | _ => AbstractEphemeralBroadcast.nextNode
      (pcall0 (JoinProgram.codecAt codec e)) crypto
      (JoinProgram.codecAt codec e) (epochSt st e h) trk id n

def RoundCtxGood {P Nonce : Type} (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (n : AbstractEphemeralBroadcast.Node) : Prop :=
  match trk.base with
  | .local_ _ ctx _ =>
    let u := ctx.unseal_
    AbstractEphemeralBroadcast.ValidContextExtra stk.extra u ∧
      AbstractEphemeralBroadcast.ValidContextNodes stk.nodes u ∧
      AbstractEphemeralBroadcast.RetireOk n trk
  | .global _ => False

def HeldProofOk {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M))
    (priv : Private P) (checks : SlotMultiviewAPI.Checks)
    (e : Nat) (pf : ViewProof) (v : ViewValue) : Prop :=
  let u := privUnsealAt pcall0 codec priv checks e pf
  u.isSome = true ∧ u.get!.1 = v

def HeldProofsOkAt {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M))
    (st : State P) (checks : SlotMultiviewAPI.Checks) (e : Nat)
    (h : Dafny.IMap.Mem st.extra e) : Prop :=
  let priv := interpretPrivate st
  ((Dafny.IMap.get st.extra e h).send.isSome = true ∧
      (Dafny.IMap.get st.extra e h).send.get!.2.isSome = true →
    HeldProofOk pcall0 codec priv checks e
      (Dafny.IMap.get st.extra e h).send.get!.2.get!
      (Dafny.IMap.get st.extra e h).send.get!.1) ∧
  ((Dafny.IMap.get st.extra e h).send.isSome = true →
    ∃ pf : ViewProof, HeldProofOk pcall0 codec priv checks e pf
        (Dafny.IMap.get st.extra e h).send.get!.1) ∧
  (∀ id : NodeID, HonestAt st id →
    ∀ hn : Dafny.IMap.Mem st.nodes[id]!.get! e,
      ((Dafny.IMap.get st.nodes[id]!.get! e hn).vproof.isSome = true →
        (privUnsealAt pcall0 codec priv checks e
          (Dafny.IMap.get st.nodes[id]!.get! e hn).vproof.get!.1).isSome =
            true) ∧
      ((Dafny.IMap.get st.nodes[id]!.get! e hn).precv.isSome = true →
        HeldProofOk pcall0 codec priv checks e
          (Dafny.IMap.get st.nodes[id]!.get! e hn).precv.get!.2
          (Dafny.IMap.get st.nodes[id]!.get! e hn).precv.get!.1))

def HeldProofsOk {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M))
    (st : State P) (checks : SlotMultiviewAPI.Checks) : Prop :=
  ∀ (e : Nat) (h : Dafny.IMap.Mem st.extra e), HeldProofsOkAt pcall0
    codec st checks e h

def StepGood {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) : Prop :=
  ProofBuilder.QueryValidity crypto codec
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
      st tr.base qy ∧
  HonestDest st tr ∧
  FlagsAreProposals st ∧
  RoundsRetirementOk st.nodes ∧
  (match tr.base with
   | .local_ _ ctx _ => HeldProofsOk pcall0 codec st ctx.checks
   | .global _ => True) ∧
  RetireOkAt st tr

noncomputable def aTr {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    AbstractSlotMultiview.Transition (Private P) Nonce :=
  { base := tr.base, abs := interpretTransition pcall0 cparams crypto
      codec st tr qy }

noncomputable def aState {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) : AbstractSlotMultiview.State (Private P) :=
  ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st

def ValidContextMergePost {P : Type}
    (pcall : AbstractSlotMultiview.PrivateCall (Private P))
    (priv priv' : Private P) (checks : SlotMultiviewAPI.Checks) : Prop :=
  ∀ (w e : Nat) (pf : ViewProof), w < e →
    let c := pcall.certified priv' w
    let u := pcall.unseal_ priv checks e pf
    c.isSome = true ∧ u.isSome = true → u.get!.1 = c.get!

def SomeVotedAt {P : Type} (st : State P) (e : Nat) : Prop :=
  ∃ id : NodeID, HonestAt st id ∧
    ∃ h : Dafny.IMap.Mem st.nodes[id]!.get! e,
      (Dafny.IMap.get st.nodes[id]!.get! e h).cvote.isSome = true ∨
      (Dafny.IMap.get st.nodes[id]!.get! e h).pcert.isSome = true

noncomputable def childFlagPart (nodes : List (Option Node)) (w : Nat)
    (x : ViewValue) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && decide ((w, x) ∈ flagsOf nodes[i].get!))

end SlotMultiviewRestriction
