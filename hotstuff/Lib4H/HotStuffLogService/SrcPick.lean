import Lib4H.HotStuffLogService.LagTargets
import Lib4H.HotStuffLogService.ClientsMarks
import Lib4H.HotStuffLogService.JoinFacts
import Lib4H.HotStuffLogService.LiveClosedP

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace SrcPick

open LiveRef LiveGlue
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue JoinFacts StoreFacts MeasureV4 LiveViews
  PhaseRunsFetch PhaseViewsX
open LearnTargets LagTargets

variable {M CS P1 P2 Nonce : Type}

def DecRecKey (value : ViewProof → ProtocolDefinitions.Value) (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n → ∀ k s, n.second.decided.get? k = some s →
    ∃ b, DecidedBlock (Ex st) s b ∧ blockKey value b = some k

def DecRecCover (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n → ∀ k s, n.second.decided.get? k = some s →
    Covered n.first.second s

def DecidedKeyExec (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
    (size : NodeID) (st : State P1 P2) : Prop :=
  ∀ s b k, DecidedBlock (Ex st) s b → blockKey value b = some k → k.1 < size →
    ExecKey.canonExpected value wf size (Ex st) s k.1 = k.2 →
    ExecKey.ExecAt wf size (ExecKey.decLog value (Ex st)) s k

theorem noteDecided_get (dec : Dafny.Map RClientsImplementation.Key SeqNum)
    (d : Option (Nat × Option RClientsAPI.Key)) (e : SeqNum) (k : RClientsAPI.Key) (s : SeqNum)
    (h : (RClientsImplementation.noteDecided dec d e).get? k = some s) :
    dec.get? k = some s ∨ d = some (s, some k) := by
  unfold RClientsImplementation.noteDecided at h
  dsimp only at h
  have h1 : ∀ (m : Dafny.Map RClientsImplementation.Key SeqNum) (P : RClientsAPI.Key → Bool),
      (if (Dafny.Map.size m == 0) = true then m else Dafny.Map.filter m P).get? k = some s →
        m.get? k = some s := by
    intro m P hm
    split at hm
    · exact hm
    · rw [Dafny.Map.get?_filter] at hm
      split at hm
      · exact hm
      · cases hm
  have h2 := h1 _ _ h
  rcases d with _ | ⟨s0, _ | key⟩
  · exact Or.inl h2
  · exact Or.inl h2
  · rw [Dafny.Map.get?_insert_eq] at h2
    split at h2
    · rename_i hk
      subst hk
      cases h2
      exact Or.inr rfl
    · exact Or.inl h2

def DR (R : RClientsAPI.Key → SeqNum → Prop) (node : AbstractRClients.Node) : Prop :=
  ∀ k s, node.decided.get? k = some s → R k s

theorem dr_releaseKey {R : RClientsAPI.Key → SeqNum → Prop} {node : AbstractRClients.Node} (h : DR R node)
    (key : RClientsAPI.Key) : DR R (AbstractRClients.releaseKey node key) := by
  unfold AbstractRClients.releaseKey
  split
  · exact h
  · exact h

theorem dr_release {R : RClientsAPI.Key → SeqNum → Prop} (keys : List RClientsAPI.Key) :
    ∀ {node : AbstractRClients.Node}, DR R node → DR R (AbstractRClients.release node keys) := by
  induction keys with
  | nil => intro node h; exact h
  | cons x xs ih =>
    intro node h
    unfold AbstractRClients.release
    rw [List.foldl_cons]
    exact ih (dr_releaseKey h x)

theorem dr_unflightDecided {R : RClientsAPI.Key → SeqNum → Prop} {node : AbstractRClients.Node}
    (h : DR R node) (d : Option (Nat × Option RClientsAPI.Key)) :
    DR R (AbstractRClients.unflightDecided node d) := by
  unfold AbstractRClients.unflightDecided
  split <;> exact h

theorem dr_admit {R : RClientsAPI.Key → SeqNum → Prop} {node : AbstractRClients.Node}
    (h : DR R node) (params expected wellformed oc) :
    DR R (AbstractRClients.admit_ params node expected wellformed oc) := by
  unfold AbstractRClients.admit_
  split
  · split <;> exact h
  · exact h

theorem dr_mark {R : RClientsAPI.Key → SeqNum → Prop} {node : AbstractRClients.Node} (h : DR R node) (p) :
    DR R (AbstractRClients.mark node p) := by
  unfold AbstractRClients.mark
  split
  · exact h
  · dsimp only
    split
    · split
      · exact h
      · exact h
    · exact h

theorem dr_nextNode {Nonce : Type} (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce) (id : NodeID)
    (node : AbstractRClients.Node) (R : RClientsAPI.Key → SeqNum → Prop) (h : DR R node)
    (hrel : ∀ ctx l, tr.base = .local_ id ctx l → ∀ s x, ctx.decided () = some (s, some x) →
      R x s) :
    DR R (AbstractRClients.nextNode pcall crypto st tr id node) := by
  unfold AbstractRClients.nextNode
  split
  next dest0 c0 l0 hb0 =>
    split
    next hid =>
      subst hid
      unfold AbstractRClients.nextNodeLocal
      rw [hb0]
      dsimp only
      split
      · exact h
      · have h4 : ∀ oc, DR R (AbstractRClients.mark (AbstractRClients.admit_ st.extra.params
            (AbstractRClients.unflightDecided (AbstractRClients.release node
              (AbstractRClients.stepped st.extra.params node c0).2.2) (c0.decided ()))
            (ExecutionLedger.expected (AbstractRClients.stepped st.extra.params node c0).1)
            c0.wellformed oc) (c0.proposed ())) :=
          fun oc => dr_mark (dr_admit (dr_unflightDecided (dr_release _ h) _) _ _ _ _) _
        intro k s hk
        rcases noteDecided_get _ _ _ k s hk with hk | hk
        · exact h4 _ k s hk
        · exact hrel c0 l0 hb0 s k hk
    · exact h
  · exact h

theorem decidedBlock_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    ∀ m b, DecidedBlock (Ex st) m b →
      DecidedBlock (Ex (nextState wf pcall0 crypto codec st tr qy)) m b := by
  have hcert := certKept_next wf pcall0 crypto codec st tr qy
  rintro m b ⟨w, bw, u, hc, hcw, hcu, hext, hh⟩
  exact ⟨w, bw, u, committed_mono_next wf pcall0 crypto codec st tr qy w hc,
    hcert _ _ hcw, hcert _ _ hcu, extends_mono hcert hext, hh⟩

theorem decidedBlock_at_of_ctx (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {d : NodeID} {c : RClientsAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (JoinStep.clTr wf crypto codec st tr qy).base = .local_ d c l)
    {n : Node} (hn : HonestNode st.nodes d n) {s : Nat} {x : RClientsAPI.Key}
    (hx : c.decided () = some (s, some x)) :
    ∃ b, DecidedBlock (Ex st) s b ∧ blockKey reqValue b = some x := by
  obtain ⟨q, trctx, l0, _, htb, hc, hch, hcs, hcl⟩ :=
    LedgerStep.clCtx_at wf pcall0 crypto codec st tr qy hqv hb hn
  subst hc
  have hnv := hinv.2.2.2 d n hn
  have hhon : HonestNode (chainSt st).nodes d n.first.first :=
    honest_nodes1 (honest_nodes1 hn)
  set evt := EnumeratedNetwork.transitionEvent crypto tr.base
  have hk : (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).decisionKey =
      (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).decision.bind
        (fun p => HotStuffLogServiceImplementation.keyOf p.2) := rfl
  have hx' : ((HotStuffLogServiceImplementation.readings wf codec evt q
      trctx.checkRequest).decision.map
      fun p => (p.1, (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).decisionKey))
      = some (s, some x) := hx
  rw [hk] at hx'
  have hde := decision_eq wf codec evt q trctx.checkRequest
    (chainPC pcall0 codec) (chainSt st) (clSt st) d n
    (hch.1 n.first.first hhon).1 hcs hcl
  revert hx'
  rw [hde]
  cases hdd : decisionOf wf (chainPC pcall0 codec) (chainSt st).extra n d evt
      trctx.checkRequest with
  | none => intro h; simp at h
  | some p =>
    intro h
    obtain ⟨hv, b, hb', hvb⟩ := decision_decided wf (chainPC pcall0 codec)
      (chainSt st) hch.2.2.2.2.1 n d _ trctx.checkRequest hnv.1 hdd
    simp only [Option.map_some, Option.bind_some, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    refine ⟨b, hb', ?_⟩
    rw [blockKey, ← hvb]
    exact h2

theorem decRecKey_init (value : ViewProof → ProtocolDefinitions.Value)
    {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : DecRecKey value st := by
  intro id n hn k s hk
  rw [(node_init hi hn).2.2] at hk
  simp [AbstractRClients.initNode, Dafny.Map.empty] at hk

theorem decRecKey_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (h : DecRecKey reqValue st) :
    DecRecKey reqValue (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' hn' k s hk
  obtain ⟨n, hn, -, -, e⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rw [e] at hk
  have hst := decidedBlock_next wf pcall0 crypto codec st tr qy
  refine dr_nextNode _ _ _ _ _ _
    (fun k s => ∃ b, DecidedBlock (Ex (nextState wf pcall0 crypto codec st tr qy)) s b ∧
      blockKey reqValue b = some k) ?_ ?_ k s hk
  · intro k s hks
    obtain ⟨b, hb, hbk⟩ := h id n hn k s hks
    exact ⟨b, hst _ _ hb, hbk⟩
  · intro ctx l hb s x hx
    obtain ⟨b, hb', hbk⟩ := decidedBlock_at_of_ctx wf pcall0 crypto codec st tr qy hinv hqv hb
      hn hx
    exact ⟨b, hst _ _ hb', hbk⟩

section Refute

variable {value : ViewProof → ProtocolDefinitions.Value} {wf : Runtime.Message → Bool}
  {size : NodeID}

theorem canon_eq_of_above {ex : AbstractChain.ExtraState P1} {k0 : RClientsAPI.Key} {e : Nat}
    (hpred : 0 < k0.2 → ExecKey.ExecKey value wf size ex (predKey k0))
    (hnot : ¬ ExecKey.ExecKey value wf size ex k0)
    (habove : 0 < k0.2 → execHeight value wf size ex (predKey k0) < e) :
    ExecKey.canonExpected value wf size ex e k0.1 = k0.2 := by
  unfold ExecKey.canonExpected
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro hlt
    obtain ⟨j, -, -, hx⟩ := MeasureV4.canon_passes wf size (ExecKey.decLog value ex) k0.1
      k0.2 0 _ (Nat.zero_le _) (by simp only [ExecKey.canonRun]; exact Nat.zero_le _) hlt
    exact hnot ⟨j, hx⟩
  · by_cases hpos : 0 < k0.2
    · have hp := hpred hpos
      have hlt := habove hpos
      have hfs : ExecKey.ExecAt wf size (ExecKey.decLog value ex)
          (execHeight value wf size ex (predKey k0)) (predKey k0) := by
        unfold execHeight; rw [dif_pos hp]; exact Nat.find_spec hp
      have hcnt := (ExecKey.execAt_counter wf size hfs).2
      have hmono := ExecKey.canonRun_mono wf size (ExecKey.decLog value ex) k0.1
        (Nat.succ_le_of_lt hlt)
      have h4 : k0.2 - 1 < ExecKey.canonRun wf size (ExecKey.decLog value ex)
          (execHeight value wf size ex (predKey k0) + 1) k0.1 := hcnt
      have h5 : k0.2 - 1 + 1 ≤ ExecKey.canonRun wf size (ExecKey.decLog value ex) e k0.1 :=
        Nat.le_trans h4 hmono
      rwa [Nat.sub_add_cancel hpos] at h5
    · rw [Nat.eq_zero_of_not_pos hpos]; exact Nat.zero_le _

theorem notDecided_views {st : State P1 P2} {k0 : RClientsAPI.Key}
    (hkey : DecRecKey value st) (hda : ClientsMarks.DecidedAboveExec st)
    (hdke : DecidedKeyExec value wf size st)
    (hpred : 0 < k0.2 → ExecKey.ExecKey value wf size (Ex st) (predKey k0))
    (hnot : ¬ ExecKey.ExecKey value wf size (Ex st) k0) (hsz : k0.1 < size)
    {d : NodeID} {n : Node} (hn : HonestNode st.nodes d n)
    (habove : 0 < k0.2 → execHeight value wf size (Ex st) (predKey k0) < n.second.ledger.exec) :
    n.second.decided.contains k0 = false := by
  cases hcon : n.second.decided.contains k0 with
  | false => rfl
  | true =>
    exfalso
    unfold Dafny.Map.contains at hcon
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hcon
    obtain ⟨b, hb, hbk⟩ := hkey d n hn k0 s hs
    have hle : n.second.ledger.exec ≤ s := hda d n hn k0 s hs
    have hce : ExecKey.canonExpected value wf size (Ex st) s k0.1 = k0.2 :=
      canon_eq_of_above hpred hnot (fun hpos => Nat.lt_of_lt_of_le (habove hpos) hle)
    exact hnot ⟨s, hdke s b k0 hb hbk hsz hce⟩

theorem notDecided_lag {st : State P1 P2} {k0 : RClientsAPI.Key}
    (h0 : lag value wf size st k0 = 0)
    (hkey : DecRecKey value st) (hda : ClientsMarks.DecidedAboveExec st)
    (hdke : DecidedKeyExec value wf size st)
    (hpred : 0 < k0.2 → ExecKey.ExecKey value wf size (Ex st) (predKey k0))
    (hnot : ¬ ExecKey.ExecKey value wf size (Ex st) k0) (hsz : k0.1 < size)
    {d : NodeID} {n : Node} (hn : HonestNode st.nodes d n) :
    n.second.decided.contains k0 = false :=
  notDecided_views hkey hda hdke hpred hnot hsz hn (lag_zero_exec h0 d n hn)

theorem leaderBehind_of_pend {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (h0 : pend value wf size st k0 = 0) : LeaderBehind value wf size st st' k0 := by
  rintro u val pf b k - - - - ⟨id, n, hn, hk⟩
  exact pend_zero_noExec h0 id n hn k hk

theorem notDecided_src {st : State P1 P2} (hkey : DecRecKey value st)
    (hda : ClientsMarks.DecidedAboveExec st) (hdke : DecidedKeyExec value wf size st)
    (hc : ExecKey.ExpectedCanon value wf size st)
    {p src : NodeID} (hnot : ¬ ExecKey.ExecKey value wf size (Ex st) (nextKey st p src))
    (hsz : src < size) {N : Node} (hN : HonestNode st.nodes p N) :
    N.second.decided.contains (nextKey st p src) = false :=
  notDecided_views hkey hda hdke (fun hpos => pred_execKey_src hc hN hpos) hnot hsz hN
    (fun hpos => hp_lt_exec_of_canon (Nat.le_of_eq (ExecKey.expected_eq_canon value wf size hc hN))
      hpos)

end Refute

def SrcPickExp (p src : NodeID) (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) : Prop :=
  match (JoinStep.chainTr wf crypto codec st tr qy).base with
  | .local_ dest ctx _ =>
    dest = p →
    ∀ node, HonestNode (chainSt st).nodes dest node → ∀ u,
      dest = AbstractChain.leader (chainSt st).extra.params (chainSt st).nodes.length u →
      (chainSt st).extra.send u = none →
      (∀ u', u < u' → ¬ AbstractChain.SomeEntered (chainSt st).nodes u') →
      ∀ q trctx, qy = some q → ctx = (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first →
        let r := HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest
        r.pview = u →
        ∀ N : Node, HonestNode st.nodes dest N → N.first.first = node →
          (nextKey st p src).2 = r.expected (nextKey st p src).1 ∧
            LiveClosedLS.PickGood wf q.second r
  | .global _ => True

theorem srcPickRest_of {value : ViewProof → ProtocolDefinitions.Value}
    {wfL : Runtime.Message → Bool} {size : NodeID}
    (p src : NodeID) (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hkey : DecRecKey value st) (hda : ClientsMarks.DecidedAboveExec st)
    (hdke : DecidedKeyExec value wfL size st) (hc : ExecKey.ExpectedCanon value wfL size st)
    (hnot : ¬ ExecKey.ExecKey value wfL size (Ex st) (nextKey st p src)) (hsz : src < size)
    (hE : SrcPickExp (M := M) (CS := CS) p src wf crypto codec st tr qy) :
    LiveClosedLS.SrcPickRest (M := M) (CS := CS) p src wf crypto codec st tr qy := by
  unfold LiveClosedLS.SrcPickRest
  unfold SrcPickExp at hE
  cases hb : (JoinStep.chainTr wf crypto codec st tr qy).base with
  | global g => trivial
  | local_ dest ctx l =>
    rw [hb] at hE
    intro hd node hnode u hl hs htop q trctx hq hctx r hpv N hN hNn
    obtain ⟨he, hg⟩ := hE hd node hnode u hl hs htop q trctx hq hctx hpv N hN hNn
    subst hd
    exact ⟨⟨notDecided_src hkey hda hdke hc hnot hsz hN, he⟩, hg⟩

end SrcPick

end HotStuffLogServiceRestriction
