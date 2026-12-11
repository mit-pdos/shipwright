import Lib4H.HotStuffLogService.ViewsHyps

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace ClientsMarks

open MeasureV2 MeasureV3

variable {M CS P1 P2 Nonce : Type}

theorem erase_get {K V : Type} [DecidableEq K] (m : Dafny.Map K V) (k k' : K) (w : V)
    (h : (m.erase k).get? k' = some w) : m.get? k' = some w := by
  by_cases hk : k' = k
  · subst hk; rw [Dafny.Map.get?_erase] at h; cases h
  · rwa [Dafny.Map.get?_erase_of_ne _ _ _ hk] at h

theorem insert_get {K V : Type} [DecidableEq K] (m : Dafny.Map K V) (k k' : K) (v w : V)
    (h : (m.insert k v).get? k' = some w) : m.get? k' = some w ∨ w = v := by
  rw [Dafny.Map.get?_insert_eq] at h
  split at h
  · cases h; exact Or.inr rfl
  · exact Or.inl h

theorem filt_ge (m : Dafny.Map RClientsAPI.Key SeqNum) (e : SeqNum) (k : RClientsAPI.Key)
    (s : SeqNum)
    (h : (if (m.size == 0) = true then m
      else m.filter (fun key => decide (m.getD key 0 ≥ e))).get? k = some s) : e ≤ s := by
  split at h
  · rename_i hz
    exfalso
    have hz' : m.size = 0 := beq_iff_eq.mp hz
    have hk : k ∈ m := by
      rw [Dafny.Map.mem_iff_get?_isSome, h]; rfl
    rw [← Dafny.Map.mem_keys] at hk
    rw [Dafny.Map.size_eq_card_keys, Finset.card_eq_zero] at hz'
    rw [hz'] at hk
    exact absurd hk (Finset.notMem_empty _)
  · rw [Dafny.Map.get?_filter] at h
    split at h
    · rename_i hge
      simp only [Dafny.Map.getD, h, Option.getD_some, decide_eq_true_eq] at hge
      exact hge
    · cases h

theorem noteDecided_ge (d : Dafny.Map RClientsAPI.Key SeqNum)
    (x : Option (Nat × Option RClientsAPI.Key)) (e : SeqNum) (k : RClientsAPI.Key) (s : SeqNum)
    (h : (RClientsImplementation.noteDecided d x e).get? k = some s) : e ≤ s :=
  filt_ge _ e k s h

def DA (n : AbstractRClients.Node) : Prop :=
  ∀ k s, n.decided.get? k = some s → n.ledger.exec ≤ s

theorem da_nextNode (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (id : NodeID)
    (node : AbstractRClients.Node) (h : DA node) :
    DA (AbstractRClients.nextNode pcall crypto S T id node) := by
  unfold AbstractRClients.nextNode
  split
  · split
    · unfold AbstractRClients.nextNodeLocal
      split
      · split
        · exact h
        · intro k s hk; exact noteDecided_ge _ _ _ k s hk
      · exact h
    · exact h
  · exact h

def DecidedAboveExec (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n → DA n.second

theorem decidedAboveExec_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : DecidedAboveExec st := by
  intro id n hn k s hk
  rw [(node_init hi hn).2.2] at hk
  simp [AbstractRClients.initNode, Dafny.Map.empty] at hk

theorem decidedAboveExec_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (h : DecidedAboveExec st) :
    DecidedAboveExec (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' hn'
  obtain ⟨n, hn, -, -, e⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rw [e]
  exact da_nextNode _ _ _ _ _ _ (h id n hn)

def Sub (a b : AbstractRClients.Node) : Prop :=
  b.proposedIn = a.proposedIn ∧ ∀ k w, b.inflight.get? k = some w → a.inflight.get? k = some w

theorem sub_refl (a : AbstractRClients.Node) : Sub a a := ⟨rfl, fun _ _ h => h⟩

theorem sub_trans {a b c : AbstractRClients.Node} (h1 : Sub a b) (h2 : Sub b c) : Sub a c :=
  ⟨h2.1.trans h1.1, fun k w h => h1.2 k w (h2.2 k w h)⟩

theorem sub_releaseKey (a : AbstractRClients.Node) (k : RClientsAPI.Key) :
    Sub a (AbstractRClients.releaseKey a k) := by
  unfold AbstractRClients.releaseKey
  split
  · exact ⟨rfl, fun k' w h => erase_get _ _ _ _ h⟩
  · exact sub_refl a

theorem sub_release (ks : List RClientsAPI.Key) : ∀ a : AbstractRClients.Node,
    Sub a (AbstractRClients.release a ks) := by
  induction ks with
  | nil => intro a; exact sub_refl a
  | cons k ks ih =>
    intro a
    unfold AbstractRClients.release
    rw [List.foldl_cons]
    exact sub_trans (sub_releaseKey a k) (ih _)

theorem sub_unflight (a : AbstractRClients.Node) (d : Option (Nat × Option RClientsAPI.Key)) :
    Sub a (AbstractRClients.unflightDecided a d) := by
  unfold AbstractRClients.unflightDecided
  split
  · exact ⟨rfl, fun k' w h => erase_get _ _ _ _ h⟩
  · exact sub_refl a

theorem sub_admit (a : AbstractRClients.Node) (params expected wellformed oc) :
    Sub a (AbstractRClients.admit_ params a expected wellformed oc) := by
  unfold AbstractRClients.admit_
  split
  · split
    · exact ⟨rfl, fun _ _ h => h⟩
    · exact sub_refl a
  · exact sub_refl a

def MarkStep (a b : AbstractRClients.Node) (p : Option (View × Option RClientsAPI.Key)) : Prop :=
  Sub a b ∨ ∃ v o, p = some (v, o) ∧ b.proposedIn = some v ∧
    ∀ k w, b.inflight.get? k = some w → a.inflight.get? k = some w ∨ w = v

theorem mark_step (a : AbstractRClients.Node) (p : Option (View × Option RClientsAPI.Key)) :
    MarkStep a (AbstractRClients.mark a p) p := by
  unfold AbstractRClients.mark
  split
  · exact Or.inl (sub_refl a)
  · rename_i v okey
    refine Or.inr ⟨v, okey, rfl, ?_⟩
    dsimp only
    split
    · split
      · exact ⟨rfl, fun k w h => insert_get _ _ _ _ _ h⟩
      · exact ⟨rfl, fun _ _ h => Or.inl h⟩
    · exact ⟨rfl, fun _ _ h => Or.inl h⟩

theorem markStep_left {a b c : AbstractRClients.Node} {p} (h1 : Sub a b) (h2 : MarkStep b c p) :
    MarkStep a c p := by
  rcases h2 with h2 | ⟨v, o, hp, hpi, hi⟩
  · exact Or.inl (sub_trans h1 h2)
  · exact Or.inr ⟨v, o, hp, hpi, fun k w h => (hi k w h).imp_left (h1.2 k w)⟩

theorem markStep_right {a b c : AbstractRClients.Node} {p} (h1 : MarkStep a b p)
    (hp : c.proposedIn = b.proposedIn) (hi : c.inflight = b.inflight) : MarkStep a c p := by
  rcases h1 with h1 | ⟨v, o, hpp, hpi, hii⟩
  · exact Or.inl ⟨hp.trans h1.1, fun k w h => h1.2 k w (hi ▸ h)⟩
  · exact Or.inr ⟨v, o, hpp, hp.trans hpi, fun k w h => hii k w (hi ▸ h)⟩

theorem nextNodeLocal_mark (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (N : AbstractRClients.Node)
    {d : NodeID} {c : RClientsAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ d c l) :
    MarkStep N (AbstractRClients.nextNodeLocal pcall crypto S T N)
      (c.proposed ()) ∨
    AbstractRClients.nextNodeLocal pcall crypto S T N = N := by
  unfold AbstractRClients.nextNodeLocal
  simp only [hb]
  split
  · exact Or.inr rfl
  · exact Or.inl (markStep_right (markStep_left (sub_trans (sub_trans
      (sub_release _ _) (sub_unflight _ _)) (sub_admit _ _ _ _ _))
      (mark_step _ _)) rfl rfl)

theorem cl_nextNode_mark (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (id : NodeID)
    (N : AbstractRClients.Node) :
    Sub N (AbstractRClients.nextNode pcall crypto S T id N) ∨
    ∃ c l v o, T.base = .local_ id c l ∧ c.proposed () = some (v, o) ∧
      (AbstractRClients.nextNode pcall crypto S T id N).proposedIn = some v ∧
      ∀ k w, (AbstractRClients.nextNode pcall crypto S T id N).inflight.get? k = some w →
        N.inflight.get? k = some w ∨ w = v := by
  unfold AbstractRClients.nextNode
  cases hb : T.base with
  | global g => exact Or.inl (sub_refl N)
  | local_ dest c l =>
    dsimp only
    by_cases hd : id = dest
    · rw [if_pos hd]
      subst hd
      cases nextNodeLocal_mark pcall crypto S T N hb with
      | inl hm =>
        rcases hm with h | ⟨v, o, hp, hpi, hi⟩
        · exact Or.inl h
        · exact Or.inr ⟨c, l, v, o, rfl, hp, hpi, hi⟩
      | inr h => rw [h]; exact Or.inl (sub_refl N)
    · rw [if_neg hd]; exact Or.inl (sub_refl N)

def IS (ex : AbstractChain.ExtraState P1) (n : Node) : Prop :=
  (∀ k w, n.second.inflight.get? k = some w → ∃ w', n.second.proposedIn = some w' ∧ w ≤ w') ∧
  (∀ w', n.second.proposedIn = some w' → ex.send w' ≠ none ∧ w' ≤ n.first.second.curView)

def InflightSent (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n → IS (Ex st) n

theorem inflightSent_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : InflightSent st := by
  intro id n hn
  have e := (node_init hi hn).2.2
  refine ⟨fun k w hk => ?_, fun w' hw => ?_⟩
  · rw [e] at hk; simp [AbstractRClients.initNode, Dafny.Map.empty] at hk
  · rw [e] at hw; simp [AbstractRClients.initNode] at hw

def ProposedSendsStep (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) : Prop :=
  ∀ d n c l v o, HonestNode st.nodes d n →
    (JoinStep.clTr wf crypto codec st tr qy).base = .local_ d c l →
    c.proposed () = some (v, o) →
    n.first.second.curView ≤ v ∧
    (Ex (nextState wf pcall0 crypto codec st tr qy)).send v ≠ none ∧
    v ≤ (AbstractChainState.nextNode (csPC pcall0 codec) crypto (csSt st)
      (JoinStep.csTr wf crypto codec st tr qy) d n.first.second).curView

theorem inflightSent_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hps : ProposedSendsStep wf pcall0 crypto codec st tr qy) (h : InflightSent st) :
    InflightSent (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' hn'
  obtain ⟨n, hn, -, e2, e3⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hsk := sendsKept_next wf pcall0 crypto codec st tr qy
  have hcv : n.first.second.curView ≤ n'.first.second.curView := by
    rw [e2]; exact (InvarCover.cs_nextNode_curView _ _ _ _ _ _).1
  obtain ⟨hI1, hI2⟩ := h id n hn
  have keep : ∀ w', n.second.proposedIn = some w' →
      (Ex (nextState wf pcall0 crypto codec st tr qy)).send w' ≠ none ∧
        w' ≤ n'.first.second.curView := by
    intro w' hw
    obtain ⟨hs, hle⟩ := hI2 w' hw
    refine ⟨fun hn0 => ?_, Nat.le_trans hle hcv⟩
    cases hx : (Ex st).send w' with
    | none => exact hs hx
    | some x => have := hsk w' x hx; simp only [Ex] at hn0; rw [this] at hn0; cases hn0
  rcases cl_nextNode_mark (clPC pcall0 codec) crypto (clSt st)
      (JoinStep.clTr wf crypto codec st tr qy) id n.second with hs |
      ⟨c, l, v, o, hb, hp, hpi, hi⟩
  · rw [← e3] at hs
    refine ⟨fun k w hk => ?_, fun w' hw => keep w' (hs.1 ▸ hw)⟩
    obtain ⟨w', hw', hle⟩ := hI1 k w (hs.2 k w hk)
    exact ⟨w', hs.1.trans hw', hle⟩
  · rw [← e3] at hpi hi
    obtain ⟨hv0, hsend, hv1⟩ := hps id n c l v o hn hb hp
    rw [← e2] at hv1
    refine ⟨fun k w hk => ⟨v, hpi, ?_⟩, fun w' hw => ?_⟩
    · rcases hi k w hk with hk0 | rfl
      · obtain ⟨w', hw', hle⟩ := hI1 k w hk0
        exact Nat.le_trans hle (Nat.le_trans (hI2 w' hw').2 hv0)
      · exact Nat.le_refl _
    · rw [hpi] at hw; cases hw
      exact ⟨hsend, hv1⟩

theorem proposedIn_ne_of {st : State P1 P2} (h : InflightSent st) {id : NodeID} {n : Node}
    (hn : HonestNode st.nodes id n) {u : View} (hu : (Ex st).send u = none) :
    n.second.proposedIn ≠ some u := fun hp => (h id n hn).2 u hp |>.1 hu

theorem not_inflight_ge_of {st : State P1 P2} (h : InflightSent st) {id : NodeID}
    {n : Node} (hn : HonestNode st.nodes id n) {u : View} (hu : (Ex st).send u = none)
    (hcv : n.first.second.curView ≤ u) (k : RClientsAPI.Key) :
    ¬ ∃ w, n.second.inflight.get? k = some w ∧ w ≥ u := by
  rintro ⟨w, hw, hge⟩
  obtain ⟨w', hw', hle⟩ := (h id n hn).1 k w hw
  obtain ⟨hs, hcv'⟩ := (h id n hn).2 w' hw'
  have : w' = u := Nat.le_antisymm (Nat.le_trans hcv' hcv) (Nat.le_trans hge hle)
  subst this
  exact hs hu

def LeaderLinked (st : State P1 P2) : Prop :=
  (clSt st).extra.params.leader0 = (chainSt st).extra.params.leader0

theorem cl_length (st : State P1 P2) :
    (clSt st).nodes.length = (chainSt st).nodes.length := by
  simp [clSt, chainSt, AbstractProtocol2Sum.state2, AbstractProtocol2Sum.state1]

theorem leadsFresh_of {pcall0 : PrePrivateCall M CS CL P1 P2}
    {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2} (h : InflightSent st)
    {d : NodeID} {n : Node} (hn : HonestNode st.nodes d n) {evt : Event}
    {q : RClientsAPI.Query}
    (hcl : AbstractRClients.QueryValidHelper (clSt st) d q n.second)
    (hlink : LeaderLinked st) {u : View}
    (hlead : AbstractChain.leader (chainSt st).extra.params (chainSt st).nodes.length u = d)
    (hu : (Ex st).send u = none) :
    q.leads u = true ∧ q.proposedIn () ≠ some u := by
  refine ⟨?_, ?_⟩
  · rw [hcl.2.2.2.2.2.2.1 u]
    apply decide_eq_true
    unfold AbstractRClients.leaderOf
    rw [hlink, cl_length]
    exact hlead
  · rw [hcl.2.1]
    exact proposedIn_ne_of h hn hu

theorem entryKnown_of (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL))
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ)
    {nd : AbstractChainState.Node}
    (h : AbstractChainState.QueryValidHelper evt q.first.second nd) :
    (HotStuffLogServiceImplementation.readings wf codec evt q
      chk).pentry.isSome = true := by
  rw [readings_pentry]
  split
  · rfl
  · rename_i he
    rw [readings_pview, he]
    dsimp only
    rw [h.2.1, h.1]
    simp [AbstractChainState.entryProof]

end ClientsMarks

end HotStuffLogServiceRestriction
