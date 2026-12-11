import Lib4H.Chain.LiveRelayExit

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRelayRound

variable {M P Nonce : Type}

def RoundEntryNone (pc : AbstractHotStuffView.PrivateCall P) (crypto : Cryptosystem Nonce)
    (sp : AbstractHotStuffView.StateProxy P) (trk : AbstractHotStuffView.Transition P Nonce) :
    Prop :=
  match trk.base, EnumeratedNetwork.transitionEvent crypto trk.base with
  | .local_ dest ctx (.message ..), .message msg sigs =>
    (AbstractHotStuffView.messageViewProof pc ctx.unseal_ false sp.extra.priv dest msg
      sigs).bind AbstractHotStuffView.proposalEntry = none
  | _, _ => True

theorem no_round_entry_view (pc : AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce)
    (sp : AbstractHotStuffView.StateProxy P) (trk : AbstractHotStuffView.Transition P Nonce)
    (d : NodeID) (ctx : HotStuffViewAPI.Context) {cr : Runtime.Time} {src : NodeID}
    {msg : Runtime.Message} {ps : List (Runtime.Message × Nonce)}
    (hb : trk.base = .local_ d ctx (.message cr src msg ps))
    (hne : sp.node.eproof = none)
    (hR : RoundEntryNone pc crypto sp trk)
    (hnv : ¬ AbstractHotStuffView.VoteEntersOnStep pc crypto sp trk) :
    (AbstractHotStuffView.nextNodeEntryProof pc crypto sp trk).isNone = true := by
  unfold RoundEntryNone at hR
  unfold AbstractHotStuffView.VoteEntersOnStep at hnv
  unfold AbstractHotStuffView.nextNodeEntryProof
  simp only [hb] at hR hnv ⊢
  simp only [hne, Option.isSome_none, Bool.false_eq_true, if_false]
  cases hev : EnumeratedNetwork.transitionEvent crypto
      (.local_ d ctx (.message cr src msg ps)) with
  | message m sigs =>
    simp only [hev] at hR hnv ⊢
    have hr : (if sp.node.vproof.isNone = true then
        (AbstractHotStuffView.messageViewProof pc ctx.unseal_ false sp.extra.priv d m
          sigs).bind AbstractHotStuffView.proposalEntry else none) = none := by
      split <;> simp_all
    rw [hr]
    cases hp : pc.eproof sp.extra.priv d m sigs with
    | none => simp [hne]
    | some p =>
      by_cases hc : ctx.checkEntry p () = true
      · exact absurd ⟨by simp [hne], p, hp, hc⟩ hnv
      · simp [hc, hne]
  | _ => simp [hne]

def RoundProposalNeedsSend (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (W : View) (e : AbstractHotStuffView.ExtraState P)
    (d : NodeID) (c : HotStuffViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (node : AbstractHotStuffView.Node),
    ChainEdgeInvar pcall0 codec st → honestLeader st W → st.extra W = some e →
    e.send = none →
    (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) W).base = .local_ d c l →
    HonestNode (stAt st W e).nodes d node →
    d = AbstractHotStuffView.leader e.params (stAt st W e).nodes.length →
    node.eproof = none →
    RoundEntryNone (pcallAt pcall0 codec W) crypto
      (AbstractHotStuffView.proxy (stAt st W e) node)
      (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) W)

def RoundLeaderNoVProof (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    Prop :=
  ∀ (st : State P) (W : View) (e : AbstractHotStuffView.ExtraState P) (d : NodeID)
    (node : AbstractHotStuffView.Node) (u : PreprepareAPI.UnsealQ)
    (msg : Runtime.Message) (sigs : List Runtime.Signature),
    ChainEdgeInvar pcall0 codec st → honestLeader st W → st.extra W = some e →
    HonestNode (stAt st W e).nodes d node →
    d = AbstractHotStuffView.leader e.params (stAt st W e).nodes.length →
    (pcallAt pcall0 codec W).vproof u e.priv d msg sigs = none

def RoundPProofNeedsSend (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    Prop :=
  ∀ (st : State P) (W : View) (e : AbstractHotStuffView.ExtraState P) (d : NodeID)
    (node : AbstractHotStuffView.Node) (u : PreprepareAPI.UnsealQ)
    (msg : Runtime.Message) (sigs : List Runtime.Signature) (p : ViewProof),
    ChainEdgeInvar pcall0 codec st → honestLeader st W → st.extra W = some e →
    HonestNode (stAt st W e).nodes d node →
    d = AbstractHotStuffView.leader e.params (stAt st W e).nodes.length →
    (pcallAt pcall0 codec W).pproof u e.priv d msg sigs = some p →
    e.send.isSome = true

theorem roundProposalNeedsSend_of (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (hA : RoundLeaderNoVProof pcall0 codec) (hB : RoundPProofNeedsSend pcall0 codec) :
    RoundProposalNeedsSend pcall0 crypto codec := by
  intro st tr qy W e d c l node hinv hl he hsn hb hn hd _hne
  have key : ∀ (u : PreprepareAPI.UnsealQ) (m : Runtime.Message)
      (s : List Runtime.Signature),
      AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec W) u false e.priv d m s
        = none := by
    intro u m s
    unfold AbstractHotStuffView.messageViewProof
    rw [hA st W e d node u m s hinv hl he hn hd]
    cases hp : (pcallAt pcall0 codec W).pproof u e.priv d m s with
    | none => rfl
    | some p =>
      have := hB st W e d node u m s p hinv hl he hn hd hp
      simp [hsn] at this
  unfold RoundEntryNone
  cases l with
  | message cr src msg ps =>
    rw [hb]
    cases hev : EnumeratedNetwork.transitionEvent crypto
        (.local_ d c (.message cr src msg ps)) with
    | message m sigs =>
      simp only [hev]
      show (AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec W) c.unseal_ false
        e.priv d m sigs).bind AbstractHotStuffView.proposalEntry = none
      rw [key]; rfl
    | _ => simp [hev]
  | _ => simp [hb]

theorem roundEntryNone_qv (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) {id : NodeID} {evt : Event}
    {q : Query} (hqv : ChildQueryValid pcall0 crypto codec st id evt q)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (W : View) (e : AbstractHotStuffView.ExtraState P)
    (d : NodeID) (c : HotStuffViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (node : AbstractHotStuffView.Node)
    (hinv : ChainEdgeInvar pcall0 codec st) (hl : honestLeader st W)
    (he : st.extra W = some e) (hsn : e.send = none)
    (hb : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) W).base = .local_ d c l)
    (hd : d = AbstractHotStuffView.leader e.params (stAt st W e).nodes.length) :
    RoundEntryNone (pcallAt pcall0 codec W) crypto
      (AbstractHotStuffView.proxy (stAt st W e) node)
      (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) W) := by
  obtain ⟨e', he', hlq⟩ := viewLQ hqv W
  rw [he] at he'; cases he'
  obtain ⟨ld, hld, n0, hn0⟩ := hl
  simp only [leaderAt, he, Option.map_some, Option.some.injEq] at hld
  have hlen : (stAt st W e).nodes.length = st.nodes.length :=
    (ProofBuilder.nodesOverNat_spec st.nodes W).symm
  have hidx : AbstractHotStuffView.leader e.params (stAt st W e).nodes.length = ld := by
    rw [hlen]; exact hld
  have hh : HonestNode (stAt st W e).nodes
      (AbstractHotStuffView.leader e.params (stAt st W e).nodes.length) (viewNode n0 W) := by
    rw [hidx]; exact viewNode_honest hinv.2.2.2.1 hn0 W
  simp only [AbstractHotStuffView.LeaderQuiet] at hlq
  obtain ⟨hA, hB, -⟩ := hlq ⟨_, hh⟩
  have hA' : ∀ (u : PreprepareAPI.UnsealQ) (m : Runtime.Message)
      (s : List Runtime.Signature),
      (pcallAt pcall0 codec W).vproof u e.priv d m s = none := by
    subst hd; exact hA
  have hB' : ∀ (u : PreprepareAPI.UnsealQ) (m : Runtime.Message)
      (s : List Runtime.Signature),
      (pcallAt pcall0 codec W).pproof u e.priv d m s = none := by
    subst hd; exact hB hsn
  have key : ∀ (u : PreprepareAPI.UnsealQ) (m : Runtime.Message)
      (s : List Runtime.Signature),
      AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec W) u false e.priv d m s
        = none := by
    intro u m s
    unfold AbstractHotStuffView.messageViewProof
    rw [hA' u m s, hB' u m s]
  unfold RoundEntryNone
  cases l with
  | message cr src msg ps =>
    rw [hb]
    cases hev : EnumeratedNetwork.transitionEvent crypto
        (.local_ d c (.message cr src msg ps)) with
    | message m sigs =>
      simp only [hev]
      show (AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec W) c.unseal_ false
        e.priv d m sigs).bind AbstractHotStuffView.proposalEntry = none
      rw [key]; rfl
    | _ => simp [hev]
  | _ => simp [hb]

theorem no_round_entry (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (st : State P) {id : NodeID} {evt : Event} {q : Query}
    (hqv : ChildQueryValid pcall0 crypto codec st id evt q)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (W : View) (e : AbstractHotStuffView.ExtraState P)
    (d : NodeID) (c : HotStuffViewAPI.Context) {cr : Runtime.Time} {src : NodeID}
    {msg : Runtime.Message} {ps : List (Runtime.Message × Nonce)}
    (node : AbstractHotStuffView.Node)
    (hinv : ChainEdgeInvar pcall0 codec st) (hl : honestLeader st W)
    (he : st.extra W = some e) (hsn : e.send = none)
    (hb : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) W).base =
      .local_ d c (.message cr src msg ps))
    (hn : HonestNode (stAt st W e).nodes d node)
    (hd : d = AbstractHotStuffView.leader e.params (stAt st W e).nodes.length)
    (hne : node.eproof = none)
    (hnv : ¬ AbstractHotStuffView.VoteEntersOnStep (pcallAt pcall0 codec W) crypto
      (AbstractHotStuffView.proxy (stAt st W e) node)
      (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) W)) :
    (AbstractHotStuffView.nextNodeEntryProof (pcallAt pcall0 codec W) crypto
      (AbstractHotStuffView.proxy (stAt st W e) node)
      (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) W)).isNone = true :=
  no_round_entry_view _ crypto _ _ d c hb hne
    (roundEntryNone_qv pcall0 crypto codec st hqv tr qy W e d c _ node hinv hl he hsn
      hb hd) hnv

end LiveRelayRound

end ChainRestriction
