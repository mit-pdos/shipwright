import Lib4H.Chained.Spec
import Framework.Pbftaux.AbstractProtocolImplementation

open Runtime (NodeID)
open ProtocolDefinitions (View)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractChained

open AbstractChain (Block ParentOk setAt CommitsExtended CommitChain ChainWellFormed)
open ChainedHotStuff (Step Reach CertQuorum honestC quorumC ThreeChain committedB)

variable {Ctx Nonce : Type}

theorem reach_steps {honest : Nat → Prop} {Q : (Nat → Prop) → Prop}
    {s s' : ChainedHotStuff.State Nat} (h : Reach honest Q s)
    (hs : Relation.ReflTransGen (Step honest Q) s s') : Reach honest Q s' := by
  induction hs with
  | refl => exact h
  | tail _ hst ih => exact Reach.step _ _ ih hst

theorem nodes_get (f : State → Transition Ctx Nonce → NodeID → Node → Node)
    (st : State) (tr : Transition Ctx Nonce) (i : Nat) :
    (ProofBuilder.nextNodes f st tr)[i]? =
      (st.nodes[i]?).map (Option.map (f st tr i)) :=
  AbstractProtocolImplementation.nextNodes_getElem? f st tr i

theorem honestC_nextNodes (f : State → Transition Ctx Nonce → NodeID → Node → Node)
    (st : State) (tr : Transition Ctx Nonce) :
    honestC (ProofBuilder.nextNodes f st tr) = honestC st.nodes := by
  funext i; apply propext
  simp only [honestC, HonestNode, nodes_get]
  generalize st.nodes[i]? = x
  rcases x with _ | _ | n <;> simp

theorem quorumC_nextNodes (f : State → Transition Ctx Nonce → NodeID → Node → Node)
    (st : State) (tr : Transition Ctx Nonce) :
    quorumC (ProofBuilder.nextNodes f st tr) = quorumC st.nodes := by
  funext Q
  simp [quorumC, ProofBuilder.nextNodes, Dafny.Seq.gen]

theorem projNodes_honest {nodes : List (Option Node)} {i : Nat} {nd : Node}
    (hn : HonestNode nodes i nd) : projNodes nodes i = toNS nd := by
  unfold projNodes ifHonest; rw [hn]

section
variable (pcall : PrivateCall) (crypto : Cryptosystem Nonce) (st : State)

theorem projNodes_other {dest : Nat} {ctx : Ctx} {l} {ab : ExtraTransition}
    {m : Nat} (hm : m ≠ dest) :
    projNodes (ProofBuilder.nextNodes (nextNode pcall crypto) st
      ⟨.local_ dest ctx l, ab⟩) m = projNodes st.nodes m := by
  unfold projNodes ifHonest
  rw [nodes_get]
  generalize st.nodes[m]? = x
  rcases x with _ | _ | n <;> simp [nextNode, hm]

theorem projNodes_dest {dest : Nat} {ctx : Ctx} {l} {ab : ExtraTransition}
    {nd : Node} (hn : HonestNode st.nodes dest nd) :
    projNodes (ProofBuilder.nextNodes (nextNode pcall crypto) st
      ⟨.local_ dest ctx l, ab⟩) dest =
      toNS (nextNodeLocal pcall crypto st nd ⟨.local_ dest ctx l, ab⟩) := by
  unfold projNodes ifHonest
  rw [nodes_get, hn]
  simp [nextNode]

theorem projNodes_absent {dest : Nat} {ctx : Ctx} {l} {ab : ExtraTransition}
    (hn : ∀ nd, ¬ HonestNode st.nodes dest nd) :
    projNodes (ProofBuilder.nextNodes (nextNode pcall crypto) st
      ⟨.local_ dest ctx l, ab⟩) = projNodes st.nodes := by
  funext m
  by_cases hm : m = dest
  · subst hm
    unfold projNodes ifHonest
    rw [nodes_get]
    generalize hx : st.nodes[m]? = x
    rcases x with _ | _ | n
    · rfl
    · rfl
    · exact absurd hx (hn n)
  · exact projNodes_other pcall crypto st hm

theorem nextNodeLocal_cases (nd : Node) (tr : Transition Ctx Nonce) :
    nextNodeLocal pcall crypto st nd tr = nd ∨
      ∃ v b, VoteOkN st.extra.certified nd v b ∧
        nextNodeLocal pcall crypto st nd tr = nd.vote st.extra.certified v b := by
  unfold nextNodeLocal
  split
  · rename_i v b _
    split_ifs with h
    · exact Or.inr ⟨v, b, h, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem certified_cases (tr : Transition Ctx Nonce) :
    (nextExtra pcall crypto st tr).certified = st.extra.certified ∨
      ∃ v b, st.extra.certified v = none ∧
        CertQuorum (honestC (ProofBuilder.nextNodes (nextNode pcall crypto) st tr))
          (quorumC (ProofBuilder.nextNodes (nextNode pcall crypto) st tr))
          (projOf st.extra.certified
            (ProofBuilder.nextNodes (nextNode pcall crypto) st tr)) v b ∧
        (nextExtra pcall crypto st tr).certified =
          setAt st.extra.certified v b := by
  dsimp only [nextExtra]
  split
  · rename_i v b _
    split_ifs with h
    · exact Or.inr ⟨v, b, h.1, h.2, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem next_global (g : EnumeratedNetwork.GlobalTransition)
    (ab : ExtraTransition) :
    (next pcall crypto st (⟨.global g, ab⟩ : Transition Ctx Nonce)).nodes =
        st.nodes ∧
      (next pcall crypto st (⟨.global g, ab⟩ : Transition Ctx Nonce)).extra =
        st.extra := by
  cases g <;> simp [next, ProofBuilder.next, nextBase, TickOk]

theorem next_local (dest : Nat) (ctx : Ctx) (l) (ab : ExtraTransition) :
    (next pcall crypto st ⟨.local_ dest ctx l, ab⟩).nodes =
        ProofBuilder.nextNodes (nextNode pcall crypto) st
          ⟨.local_ dest ctx l, ab⟩ ∧
      (next pcall crypto st ⟨.local_ dest ctx l, ab⟩).extra =
        nextBase pcall crypto st ⟨.local_ dest ctx l, ab⟩ := by
  simp [next, ProofBuilder.next]

theorem nodes_next (tr : Transition Ctx Nonce) :
    honestC (next pcall crypto st tr).nodes = honestC st.nodes ∧
      quorumC (next pcall crypto st tr).nodes = quorumC st.nodes := by
  rcases tr with ⟨base, ab⟩
  cases base with
  | global g => rw [(next_global pcall crypto st g ab).1]; exact ⟨rfl, rfl⟩
  | local_ dest ctx l =>
    rw [(next_local pcall crypto st dest ctx l ab).1]
    exact ⟨honestC_nextNodes _ _ _, quorumC_nextNodes _ _ _⟩

theorem sim_vote (dest : Nat) (ctx : Ctx) (l) (ab : ExtraTransition)
    (c : View → Option Block) (hc : c = st.extra.certified) :
    Relation.ReflTransGen (Step (honestC st.nodes) (quorumC st.nodes))
      (projOf c st.nodes)
      (projOf c (ProofBuilder.nextNodes (nextNode pcall crypto) st
        ⟨.local_ dest ctx l, ab⟩)) := by
  subst hc
  by_cases hd : ∃ nd, HonestNode st.nodes dest nd
  · obtain ⟨nd, hn⟩ := hd
    rcases nextNodeLocal_cases pcall crypto st nd ⟨.local_ dest ctx l, ab⟩ with
      heq | ⟨v, b, hv, heq⟩
    · have : projNodes (ProofBuilder.nextNodes (nextNode pcall crypto) st
          ⟨.local_ dest ctx l, ab⟩) = projNodes st.nodes := by
        funext m
        by_cases hm : m = dest
        · subst hm; rw [projNodes_dest pcall crypto st hn, heq, projNodes_honest hn]
        · exact projNodes_other pcall crypto st hm
      simp only [projOf, this]
      exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      have hs := projNodes_honest hn
      have : projOf st.extra.certified (ProofBuilder.nextNodes (nextNode pcall crypto)
          st ⟨.local_ dest ctx l, ab⟩) =
          { projOf st.extra.certified st.nodes with
            node := fun m => if m = dest then
              ((projOf st.extra.certified st.nodes).node dest).vote
                (projOf st.extra.certified st.nodes).certified v b
              else (projOf st.extra.certified st.nodes).node m } := by
        simp only [projOf]
        congr 1
        funext m
        by_cases hm : m = dest
        · subst hm
          rw [if_pos rfl, projNodes_dest pcall crypto st hn, heq, hs]; rfl
        · rw [if_neg hm, projNodes_other pcall crypto st hm]
      have e : (projOf st.extra.certified st.nodes).node dest = toNS nd := hs
      have hvote : ChainedHotStuff.VoteOk (honestC st.nodes)
          (projOf st.extra.certified st.nodes) dest v b := by
        unfold ChainedHotStuff.VoteOk
        rw [e]
        exact ⟨⟨nd, hn⟩, hv.1, hv.2.1, hv.2.2⟩
      rw [this]
      convert Step.vote (honest := honestC st.nodes) (Quorum := quorumC st.nodes)
        (projOf st.extra.certified st.nodes) dest v b hvote
  · have hn : ∀ nd, ¬ HonestNode st.nodes dest nd := fun nd h => hd ⟨nd, h⟩
    simp only [projOf, projNodes_absent pcall crypto st hn]
    exact Relation.ReflTransGen.refl

theorem sim (tr : Transition Ctx Nonce) :
    Relation.ReflTransGen (Step (honestC st.nodes) (quorumC st.nodes))
      (proj st) (proj (next pcall crypto st tr)) := by
  rcases tr with ⟨base, ab⟩
  cases base with
  | global g =>
    have h := next_global (Ctx := Ctx) pcall crypto st g ab
    simp only [proj, h.1, h.2]
    exact Relation.ReflTransGen.refl
  | local_ dest ctx l =>
    have h := next_local pcall crypto st dest ctx l ab
    have hv := sim_vote pcall crypto st dest ctx l ab _ rfl
    simp only [proj, h.1, h.2]
    by_cases hd : ∃ nd, HonestNode st.nodes dest nd
    · obtain ⟨nd, hn⟩ := hd
      have hb : nextBase pcall crypto st ⟨.local_ dest ctx l, ab⟩ =
          nextExtra pcall crypto st ⟨.local_ dest ctx l, ab⟩ := by
        unfold nextBase ifHonest; dsimp only; rw [hn]
      rw [hb]
      refine hv.trans ?_
      rcases certified_cases pcall crypto st ⟨.local_ dest ctx l, ab⟩ with
        hc | ⟨v, b, he, hq, hc⟩
      · rw [hc]
      · rw [hc]
        apply Relation.ReflTransGen.single
        rw [honestC_nextNodes, quorumC_nextNodes] at hq
        exact Step.certify _ v b he hq
    · have hb : nextBase pcall crypto st ⟨.local_ dest ctx l, ab⟩ = st.extra := by
        unfold nextBase ifHonest
        dsimp only
        split
        · rename_i n hx; exact absurd ⟨n, hx⟩ hd
        · rfl
      rw [hb]
      exact hv

end

theorem proj_init {st : State} (h : Init st) :
    proj st = ChainedHotStuff.init Nat := by
  show ChainedHotStuff.State.mk _ _ = ChainedHotStuff.State.mk _ _
  congr 1
  · funext w; exact h.2.1 w
  · funext i
    unfold projNodes ifHonest
    generalize hx : st.nodes[i]? = x
    rcases x with _ | _ | n
    · rfl
    · rfl
    · rw [h.1 i n hx]; rfl

theorem reach_proj {pcall : PrivateCall} {crypto : Cryptosystem Nonce}
    {st : State} (hr : Reachable (Ctx := Ctx) pcall crypto st) :
    Reach (honestC st.nodes) (quorumC st.nodes) (proj st) := by
  induction hr with
  | init st h => rw [proj_init h]; exact Reach.init
  | step st tr _ ih =>
    rw [(nodes_next pcall crypto st tr).1, (nodes_next pcall crypto st tr).2]
    exact reach_steps ih (sim pcall crypto st tr)

theorem commitsExtended_spec {pcall : PrivateCall} {crypto : Cryptosystem Nonce}
    {st : State} (hq : ProofBuilder.Params.HonestQuorum st.nodes)
    (hr : Reachable (Ctx := Ctx) pcall crypto st) :
    CommitsExtended st.extra.certified (committedB st.extra.certified) :=
  ChainedHotStuff.commitsExtended_chained_concrete hq (reach_proj hr)

theorem commitChain_spec {pcall : PrivateCall} {crypto : Cryptosystem Nonce}
    {st : State} (hq : ProofBuilder.Params.HonestQuorum st.nodes)
    (hr : Reachable (Ctx := Ctx) pcall crypto st) :
    CommitChain st.extra.certified (committedB st.extra.certified) :=
  ChainedHotStuff.commitChain_chained_concrete hq (reach_proj hr)

theorem chainWellFormed_spec {pcall : PrivateCall} {crypto : Cryptosystem Nonce}
    {st : State} (hq : ProofBuilder.Params.HonestQuorum st.nodes)
    (hr : Reachable (Ctx := Ctx) pcall crypto st) :
    ChainWellFormed st.extra.certified :=
  ChainedHotStuff.chainWellFormed_chained_concrete hq (reach_proj hr)

theorem nowCommitted_sound {st st' : State} {u : View}
    (h : nowCommitted st st' = some u) : committedB st'.extra.certified u = true := by
  unfold nowCommitted at h
  split at h
  · rename_i hex
    injection h with h
    subst h
    exact decide_eq_true (Classical.choose_spec hex).1
  · cases h

end AbstractChained
