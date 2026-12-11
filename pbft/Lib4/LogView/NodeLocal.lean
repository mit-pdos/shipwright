import Lib4.LogView.Extra

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogViewRestriction

noncomputable def concreteStepNode {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID) : AbstractLogView.Node :=
  let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
  interpretNodeHelper ((vx.node' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args) id args.st.nodes[id]!.get!)

noncomputable def abstractStepNode {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID) : AbstractLogView.Node :=
  let ast := ProofBuilder.semiInterpretStateExtra args.codec
    interpretExtra interpretNode args.st
  let atr : AbstractNetwork.Transition LogViewAPI.Context Nonce
      (AbstractLogView.ExtraTransition (Private P1 P2)) :=
    { base := args.tr.base,
      abs := interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy }
  AbstractLogView.nextNode ((interpretPrivateCall args.pcall0) args.codec)
    args.crypto args.codec ast atr id
    (interpretNodeHelper args.st.nodes[id]!.get!)

theorem concreteStepNode_next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (n : Node)
    (hn : args.st.nodes[dest]! = some n) : concreteStepNode args dest =
      interpretNodeHelper ((next args).nodes[dest]!.get!) := by
  rw [next_nodes_local args dest ctx l hb dest, hn]
  simp only [concreteStepNode, hn, Option.map_some, Option.get!_some]

theorem abstractStepNode_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (n : Node)
    (hn : args.st.nodes[dest]! = some n) :
    abstractStepNode args dest = AbstractLogView.nextNodeLocal
      ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec (abstractStateOf args)
      (abstractTransitionOf args) dest (interpretNodeHelper n) := by
  have hatr : (abstractTransitionOf args).base = .local_ dest ctx l := hb
  simp only [abstractStepNode, AbstractLogView.nextNode, hn, Option.get!_some]
  split_ifs with hc
  · rfl
  · exfalso; apply hc; rw [hb]

theorem vc_nextNodeLocal_time {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st tr).time =
      match tr.base with
      | .local_ _ _ (.timeout lt) => if st.node.time < lt ∧
          lt ≤ st.time then lt else st.node.time
      | _ => st.node.time := by
  obtain ⟨base, abs⟩ := tr
  unfold AbstractViewChangeVote.nextNodeLocal
  cases base with
  | global g =>
     simp
      [AbstractViewChangeVote.InterruptWakeOk, AbstractViewChangeVote.TimeoutOk]
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      by_cases hw :
          AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨.local_ dest ctx .interrupt, abs⟩
      · simp only [hw, ↓reduceIte]
        cases ctx.interrupt () <;> rfl
      · simp only [hw, ↓reduceIte, AbstractViewChangeVote.TimeoutOk]
    | timeout t =>
      have hw :
          ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.timeout t), abs⟩ := by
        simp [AbstractViewChangeVote.InterruptWakeOk]
      simp only [hw, ↓reduceIte, AbstractViewChangeVote.TimeoutOk]
      all_goals split_ifs <;> simp_all
    | message cr src msg ps =>
      have hw :
          ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractViewChangeVote.InterruptWakeOk]
      have ht :
          ¬ AbstractViewChangeVote.TimeoutOk (Nonce := Nonce) st.node st.time
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractViewChangeVote.TimeoutOk]
      simp only [hw, ht, ↓reduceIte, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractViewChangeVote.Node.time]
      split_ifs <;> rfl

theorem viewChangeInterrupt_wake_unseals {Message : Type}
    (codec : Codec.Bytes Message) (q : LogViewImplementation.Query2)
    (ctx : LogViewAPI.Context) (msg : Runtime.Message) (sigs : List Signature)
    (hok : AbstractEphemeralLog.NowEnterViewOk codec (.message msg sigs)
        q.first.nowEnterView) (p : ViewProof) (v : ViewValue)
    (o : Option ValueCertificate)
    (h : LogViewImplementation.viewChangeInterrupt q ctx
      (.message msg sigs) () = ViewChangeVoteAPI.InterruptR.wake p v o) :
    ctx.unseal_ p () = some (v, o) := by
  unfold LogViewImplementation.viewChangeInterrupt at h
  simp only at h
  split_ifs at h with he hv
  · have := hok _ _ (by simpa using he)
    simp only at this
    obtain ⟨-, hu⟩ := this
    simp only [ViewChangeVoteAPI.InterruptR.wake.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hu
  · simp only [ViewChangeVoteAPI.InterruptR.wake.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Bool.and_eq_true] at hv
    obtain ⟨-, hs⟩ := hv
    generalize ctx.unseal_ _ () = r at hs ⊢
    cases r with
    | none => cases hs
    | some x => rfl

theorem vc_nnl_vproof_interrupt {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (d : Nat) (c : ViewChangeVoteAPI.Context)
    (abs : AbstractViewChangeVote.ExtraTransition Private)
    (h : st.node.vproof = none) (p : ViewProof) (v : ViewValue)
    (o : Option ValueCertificate) : (c.interrupt () = .wake p v o →
      (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
        ⟨.local_ d c .interrupt, abs⟩).vproof = some (p, v, o)) ∧
    (c.interrupt () = .noop →
      (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
        ⟨.local_ d c .interrupt, abs⟩).vproof = none) := by
  constructor
  · intro hc
    have hw : AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
        ⟨.local_ d c .interrupt, abs⟩ := by
      simp [AbstractViewChangeVote.InterruptWakeOk, h, hc]
    unfold AbstractViewChangeVote.nextNodeLocal
    simp only [hw, ↓reduceIte, hc]
  · intro hc
    have hw : ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
        ⟨.local_ d c .interrupt, abs⟩ := by
      simp [AbstractViewChangeVote.InterruptWakeOk, hc]
    unfold AbstractViewChangeVote.nextNodeLocal
    simp [hw, AbstractViewChangeVote.TimeoutOk, h]

theorem vc_nnl_vproof_timeout {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (d : Nat) (c : ViewChangeVoteAPI.Context)
    (abs : AbstractViewChangeVote.ExtraTransition Private) (t : Time) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
        ⟨.local_ d c (.timeout t), abs⟩).vproof = st.node.vproof := by
  have hw : ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
      ⟨.local_ d c (.timeout t), abs⟩ := by
    simp [AbstractViewChangeVote.InterruptWakeOk]
  unfold AbstractViewChangeVote.nextNodeLocal
  simp only [hw, ↓reduceIte]
  split_ifs <;> rfl

theorem vc_nnl_vproof_message {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (d : Nat) (c : ViewChangeVoteAPI.Context)
    (abs : AbstractViewChangeVote.ExtraTransition Private)
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce)) (h : st.node.vproof = none) :
    let sigs := EnumeratedNetwork.signMessages crypto ps src
    let P := (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
        ⟨.local_ d c (.message cr src msg ps), abs⟩).vproof
    P = none ∨ ((vv.vote msg sigs).isSome = true ∧
       AbstractViewChangeVote.MessageEnterOk vv st.node st.snode
         (vv.vote msg sigs).get! c.checkViewProof ∧
       ∃ val ocert, P = some ((vv.vote msg sigs).get!.proof, val, ocert) ∧
         (ocert.isSome = true → ∃ p, c.interrupt () = .wake p val ocert)) := by
  intro sigs P
  have hw : ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
      ⟨.local_ d c (.message cr src msg ps), abs⟩ := by
    simp [AbstractViewChangeVote.InterruptWakeOk]
  have ht : ¬ AbstractViewChangeVote.TimeoutOk (Nonce := Nonce) st.node st.time
      ⟨.local_ d c (.message cr src msg ps), abs⟩ := by
    simp [AbstractViewChangeVote.TimeoutOk]
  simp only [P]
  unfold AbstractViewChangeVote.nextNodeLocal
  simp only [hw, ht, ↓reduceIte, EnumeratedNetwork.transitionEvent,
    apply_ite AbstractViewChangeVote.Node.vproof]
  split_ifs with hc hm
  all_goals first
    | (left; exact h)
    | (right
       refine ⟨hc.1, hc.2.2.2, ?_⟩
       cases hi : c.interrupt () with
       | wake p v o => exact ⟨v, o, by simp [sigs], fun _ => ⟨p, rfl⟩⟩
       | noop => exact ⟨none, none, by simp [sigs], fun h' => by simp at h'⟩)

theorem adopted_vote_proof_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ dest _ _ => id =
                                   dest | .global _ => False)
    (h3 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :

    (concreteStepNode args id).vcproof =
        (abstractStepNode args id).vcproof := by
  cases hb : args.tr.base with
  | global g => rw [hb] at h2; exact h2.elim
  | local_ dest ctx l =>
    rw [hb] at h2
    subst h2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h3.2
    rw [concreteStepNode_next args id ctx l hb n hn, abstractStepNode_local args
        id ctx l hb n hn]
    obtain ⟨hlen, -, hds, -⟩ := step_nodes args id ctx l hb h3
    have hpost : (abstractTransitionOf args).abs.vcproof =
        ((next args).nodes[id]!.get!).second.vproof := by
      simp only [abstractTransitionOf, interpretTransition, hb, hlen,
        h3.1, hds, and_self, ↓reduceIte]
    have hatr : (abstractTransitionOf args).base = .local_ id ctx l := hb
    simp only [AbstractLogView.nextNodeLocal, hatr, interpretNodeHelper]
    unfold AbstractLogView.voteProofNext AbstractLogView.voteProofWake
    rw [hatr, hpost]
    simp only
    obtain ⟨q, hq, hqv, hr⟩ := honestQuery args h1 id ctx l hb h3
    have ht2e := (transition1_honest args id ctx l q h3 hr).2
    obtain ⟨c2, l2, ht2, hd⟩ := next_dest args id ctx l hb n hn
    rw [hd, Option.get!_some]
    simp only
    have hlk : AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ id
        (LogViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l)) q ctx) l) =
            .local_ id c2 l2 := by
      have := ht2; rw [ht2e] at this; exact this
    generalize AbstractProtocol2ViewChange.transition2 args.codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 args.st
      (restrictedTransition args) = T at ht2 ⊢
    obtain ⟨b2, a2⟩ := T
    simp only at ht2
    subst ht2
    by_cases hvp : n.second.vproof.isSome = true
    · obtain ⟨e1, -⟩ := vc_nextNodeLocal_vproof
        (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
          args.crypto
        (AbstractProtocol2ViewChange.codec2 args.codec)
          (AbstractViewChangeVote.proxy
          (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
          (AbstractProtocol2ViewChange.state2 args.st)
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ id c2 l2)) n.second)
            ⟨.local_ id c2 l2, a2⟩ hvp
      rw [e1]
      simp [hvp, AbstractViewChangeVote.proxy]
    · have hnone : n.second.vproof = none := by simpa using hvp
      simp only [hvp, Bool.false_eq_true, ↓reduceIte]
      have hEL : AbstractEphemeralLog.NowEnterViewOk
          (AbstractProtocol2ViewChange.codec1 args.codec)
          (EnumeratedNetwork.transitionEvent args.crypto args.tr.base)
            q.first.nowEnterView := by
        have := hqv.1
        simp only [AbstractEphemeralLog.spec, AbstractEphemeralLog.QueryValid]
            at this
        exact this.2.2.2.2.2.2.2.2.2.2.1
            ⟨_, honestNode_of_guard (state1_honest args.st id h3)⟩
      rw [hb] at hEL
      have hvp' : (AbstractViewChangeVote.proxy
          (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
          (AbstractProtocol2ViewChange.state2 args.st)
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ id c2 l2))
            n.second).node.vproof = none := hnone
      cases l with
      | interrupt =>
        simp only [AbstractProtocol2ViewChange.lockstep2,
          EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
        obtain ⟨rfl, rfl⟩ := hlk
        cases hci : ctx.interrupt () with
        | send num val pay ocert =>
          rw [(vc_nnl_vproof_interrupt _ _ _ _ _ _ _ hvp' pay val ocert).1 (by
            simp [LogViewImplementation.context,
              LogViewImplementation.viewChangeContext,
              LogViewImplementation.viewChangeInterrupt,
                EnumeratedNetwork.transitionEvent, hci])]
          simp
        | wake pay val ocert =>
          rw [(vc_nnl_vproof_interrupt _ _ _ _ _ _ _ hvp' pay val ocert).1 (by
            simp [LogViewImplementation.context,
              LogViewImplementation.viewChangeContext,
              LogViewImplementation.viewChangeInterrupt,
                EnumeratedNetwork.transitionEvent, hci])]
          simp
        | noop =>
          rw [(vc_nnl_vproof_interrupt _ _ _ _ _ _ _ hvp' default
              default none).2 (by
            simp [LogViewImplementation.context,
              LogViewImplementation.viewChangeContext,
              LogViewImplementation.viewChangeInterrupt,
                EnumeratedNetwork.transitionEvent, hci])]
          simp [hnone]
      | timeout t =>
        simp only [AbstractProtocol2ViewChange.lockstep2,
          EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
        obtain ⟨rfl, rfl⟩ := hlk
        rw [vc_nnl_vproof_timeout]
        simp [hvp', hnone]
      | message cr src msg ps =>
        simp only [EnumeratedNetwork.transitionEvent] at hEL
        simp only [AbstractProtocol2ViewChange.lockstep2] at hlk
        simp only [false_and, ↓reduceIte, Option.isSome_none,
            Bool.false_eq_true]
        cases hdec : args.codec.dec msg with
        | none =>
          simp only [hdec, EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
          obtain ⟨rfl, rfl⟩ := hlk
          cases hci : (LogViewImplementation.viewChangeInterrupt q ctx
              (.message msg (EnumeratedNetwork.signMessages args.crypto ps src)) ()) with
          | wake p v o =>
            have hu :=
                viewChangeInterrupt_wake_unseals _ q ctx msg _ hEL p v o hci
            rw [(vc_nnl_vproof_interrupt _ _ _ _ _ _ _ hvp' p v o).1 hci]
            simp only [Option.isSome_some, Option.get!_some, hu, true_and]
            exact (ite_pos' (fun _ => ⟨p, hu⟩)).symm
          | noop =>
            rw [(vc_nnl_vproof_interrupt _ _ _ _ _ _ _ hvp' default
                default none).2 hci]
            simp [hnone]
        | some m =>
          cases m with
          | first b =>
            simp only [hdec, EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
            obtain ⟨rfl, rfl⟩ := hlk
            cases hci : (LogViewImplementation.viewChangeInterrupt q ctx
                (.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
                  ()) with
            | wake p v o =>
              have hu :=
                  viewChangeInterrupt_wake_unseals _ q ctx msg _ hEL p v o hci
              rw [(vc_nnl_vproof_interrupt _ _ _ _ _ _ _ hvp' p v o).1 hci]
              simp only [Option.isSome_some, Option.get!_some, hu, true_and]
              exact (ite_pos' (fun _ => ⟨p, hu⟩)).symm
            | noop =>
              rw [(vc_nnl_vproof_interrupt _ _ _ _ _ _ _ hvp' default
                  default none).2 hci]
              simp [hnone]
          | second vcm =>
            simp only [hdec, EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
            obtain ⟨rfl, rfl⟩ := hlk
            rcases vc_nnl_vproof_message _ _ _ _ _ _ _ cr src msg ps
                hvp' with hP | hP
            · rw [hP]; simp [hnone]
            · obtain ⟨-, hme, val, ocert, hP, hw⟩ := hP
              rw [hP]
              have hu1 := hme.1 (by simp [AbstractViewChangeVote.proxy, hnone])
              simp only [LogViewImplementation.context,
                LogViewImplementation.viewChangeContext,
                LogViewAPI.checkViewProof,
                  RuntimeLibrary.futureOptionBool] at hu1
              simp only [Option.isSome_some, Option.get!_some, hu1, true_and]
              refine (ite_pos' ?_).symm
              intro hoc
              obtain ⟨p, hp⟩ := hw hoc
              simp only [LogViewImplementation.context,
                LogViewImplementation.viewChangeContext,
                EnumeratedNetwork.transitionEvent] at hp
              exact ⟨p, viewChangeInterrupt_wake_unseals _ q ctx msg _ hEL
                  p val ocert hp⟩

private theorem ite_none_isSome {α : Type} {c : Prop}
    [Decidable c] {a : Option α}
    (h : (if c then a else none).isSome = true) : c ∧ a.isSome = true := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; exact absurd h (by simp)

theorem vc_nnl_send_vproof {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce)
    (h1 : (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
        tr).send.isSome = true) (h2 : st.node.send.isNone = true) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st tr).vproof.isSome =
      true := by
  obtain ⟨base, abs⟩ := tr
  revert h1
  unfold AbstractViewChangeVote.nextNodeLocal
  cases base with
  | global g =>
     simp_all
      [AbstractViewChangeVote.InterruptWakeOk, AbstractViewChangeVote.TimeoutOk]
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      by_cases hw :
          AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨.local_ dest ctx .interrupt, abs⟩
      · simp only [hw, ↓reduceIte]
        cases ctx.interrupt () <;> simp_all
      · simp only [hw, ↓reduceIte, AbstractViewChangeVote.TimeoutOk]
        simp_all
    | timeout t =>
      have hw :
          ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.timeout t), abs⟩ := by
        simp [AbstractViewChangeVote.InterruptWakeOk]
      simp only [hw, ↓reduceIte, apply_ite AbstractViewChangeVote.Node.vproof,
        apply_ite AbstractViewChangeVote.Node.send]
      split_ifs with ht hf <;> simp_all [AbstractViewChangeVote.NodeFirstSendOk]
    | message cr src msg ps =>
      have hw :
          ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractViewChangeVote.InterruptWakeOk]
      have ht :
          ¬ AbstractViewChangeVote.TimeoutOk (Nonce := Nonce) st.node st.time
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractViewChangeVote.TimeoutOk]
      have h2' : st.node.send = none := Option.isNone_iff_eq_none.mp h2
      simp only [hw, ht, ↓reduceIte, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractViewChangeVote.Node.vproof,
          apply_ite AbstractViewChangeVote.Node.send,
        h2', ite_self]
      intro hs
      obtain ⟨hC1, -⟩ := ite_none_isSome hs
      rw [ite_eq_left hC1]
      by_cases hv : st.node.vproof.isSome = true <;> simp [hv]

theorem first_send_agree {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (id : Nat) (ctx : LogViewAPI.Context) (t : Time)
    (hb : args.tr.base = .local_ id ctx (.timeout t)) (n : Node)
    (hn : args.st.nodes[id]! = some n) (h3 : id < args.st.nodes.length)
    (c2 : ViewChangeVoteAPI.Context)
    (a2 : AbstractViewChangeVote.ExtraTransition P2) (ev : Event) :
    AbstractViewChangeVote.NodeFirstSendOk (Nonce := Nonce)
        (AbstractViewChangeVote.proxy
        (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
        (AbstractProtocol2ViewChange.state2 args.st) ev n.second)
        ⟨.local_ id c2 (.timeout t), a2⟩ ↔
      AbstractLogView.NodeFirstSendOk (abstractStateOf args)
        (abstractTransitionOf args) := by
  have hatr : (abstractTransitionOf args).base = .local_ id ctx (.timeout t) :=
      hb
  have hA := abstractStateOf_honest args id ⟨h3, by rw [hn]; rfl⟩
  have hAn : (abstractStateOf args).nodes[id]!.get! =
      interpretNodeHelper n := by
    rw [abstractStateOf_node_get args id (by rw [hn]; rfl), hn]; rfl
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
  rw [AbstractLogView.nodeFirstSendOk_old]
  rw [hatr]
  simp only [AbstractViewChangeVote.NodeFirstSendOk,
    AbstractViewChangeVote.TimeoutOk,
    AbstractViewChangeVote.proxy, AbstractProtocol2ViewChange.state2]
  simp only [hAn, interpretNodeHelper, abstractStateOf_nodes_length,
      hA.2, true_and]
  simp only [abstractStateOf, ProofBuilder.semiInterpretStateExtra,
      interpretExtra]
  rw [← hl2]
  constructor
  · rintro ⟨⟨htl, htt⟩, hsn, hdur, hvp⟩
    have hvp' : n.second.vproof.isNone = false := by
      cases h : n.second.vproof <;> simp_all
          [-AbstractProtocol2Sum.nodes1_length,
          -AbstractProtocol2Sum.nodes2_length]
    have hgt : t > n.second.time := htl
    simp only [hvp', hgt, Bool.false_eq_true, ↓reduceIte] at hdur
    exact ⟨h3, by simpa using hsn, hvp, hdur, htl, htt⟩
  · rintro ⟨-, hsn, hvp, hdur, htl, htt⟩
    have hvp' : n.second.vproof.isNone = false := by
      cases h : n.second.vproof <;> simp_all
          [-AbstractProtocol2Sum.nodes1_length,
          -AbstractProtocol2Sum.nodes2_length]
    have hgt : t > n.second.time := htl
    refine ⟨⟨htl, htt⟩, by simpa using hsn, ?_, hvp⟩
    simp only [hvp', hgt, Bool.false_eq_true, ↓reduceIte]
    exact hdur

theorem viewChange_vote_sent_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ dest _ _ => id =
                                   dest | .global _ => False)
    (h3 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :

    (concreteStepNode args id).vcsent = (abstractStepNode args id).vcsent := by
  have hav := adopted_vote_proof_step args id h1 h2 h3
  cases hb : args.tr.base with
  | global g => rw [hb] at h2; exact h2.elim
  | local_ dest ctx l =>
    rw [hb] at h2
    subst h2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h3.2
    rw [concreteStepNode_next args id ctx l hb n hn, abstractStepNode_local args
      id ctx l hb n hn] at hav ⊢
    have hatr : (abstractTransitionOf args).base = .local_ id ctx l := hb
    have hvpn : AbstractLogView.voteProofNext (interpretNodeHelper n)
        (abstractTransitionOf args) =
        ((next args).nodes[id]!.get!).second.vproof := by
      have e := hav
      simp only [interpretNodeHelper] at e
      rw [e]
      unfold AbstractLogView.nextNodeLocal
      rw [hatr]
      rfl
    obtain ⟨hlen, -, hds, -⟩ := step_nodes args id ctx l hb h3
    have hearly : (abstractTransitionOf args).abs.earlysend = decide
        (match args.tr.base with
         | .local_ dest _ (.message _ _ _ _) =>
           dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true ∧
           args.st.nodes[dest]!.get!.second.send.isNone = true ∧
           dest < (next args).nodes.length ∧
               (next args).nodes[dest]!.isSome = true ∧
           (next args).nodes[dest]!.get!.second.send.isSome = true
         | _ => False) := rfl
    unfold AbstractLogView.nextNodeLocal
    rw [hatr]
    simp only
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hvpn]
    simp only [interpretNodeHelper]
    obtain ⟨c2, l2, ht2, hd⟩ := next_dest args id ctx l hb n hn
    obtain ⟨c, hr⟩ := restrictedTransition_local args id ctx l hb
    have hlk :
        AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ id c l) =
        .local_ id c2 l2 := by
      rw [← transition2_honest args.codec _ args.st _ id c l hr h3]; exact ht2
    have hAn : (abstractStateOf args).nodes[id]!.get! =
        interpretNodeHelper n := by
      rw [abstractStateOf_node_get args id h3.2, hn]; rfl
    have hA := abstractStateOf_honest args id h3
    rw [hd, Option.get!_some]
    simp only
    generalize AbstractProtocol2ViewChange.transition2 args.codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 args.st
      (restrictedTransition args) = T at ht2 hd ⊢
    obtain ⟨b2, a2⟩ := T
    simp only at ht2
    subst ht2
    constructor
    · intro hpost
      by_cases hs0 : n.second.send.isSome = true
      · exact Or.inl hs0
      right
      rcases (vc_nextNodeLocal_send_isSome _ _ _ _ _).mp hpost with hs | hf | hm
      · exact absurd hs hs0
      · left
        cases l with
        | timeout t =>
          simp only [AbstractProtocol2ViewChange.lockstep2,
            EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
          obtain ⟨rfl, rfl⟩ := hlk
          exact (first_send_agree args id ctx t hb n hn h3.1 _ a2 _).mp hf
        | interrupt =>
          simp only [AbstractProtocol2ViewChange.lockstep2,
            EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
          obtain ⟨rfl, rfl⟩ := hlk
          simp [AbstractViewChangeVote.NodeFirstSendOk,
              AbstractViewChangeVote.TimeoutOk] at hf
        | message cr src msg ps =>
          simp only [AbstractProtocol2ViewChange.lockstep2] at hlk
          split at hlk
          all_goals
            simp only [EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
            obtain ⟨rfl, rfl⟩ := hlk
            simp [AbstractViewChangeVote.NodeFirstSendOk,
                AbstractViewChangeVote.TimeoutOk] at hf
      · right
        cases l with
        | timeout t =>
          simp only [AbstractProtocol2ViewChange.lockstep2,
            EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
          obtain ⟨rfl, rfl⟩ := hlk
          simp at hm
        | interrupt =>
          simp only [AbstractProtocol2ViewChange.lockstep2,
            EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
          obtain ⟨rfl, rfl⟩ := hlk
          simp at hm
        | message cr src msg ps =>
          refine ⟨?_, vc_nnl_send_vproof _ _ _ _ _ hpost
            (by simp only [AbstractViewChangeVote.proxy]; simpa using hs0)⟩
          simp only [AbstractProtocol2ViewChange.lockstep2] at hlk
          split at hlk
          · simp only [EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
            obtain ⟨rfl, rfl⟩ := hlk
            simp only [EnumeratedNetwork.transitionEvent] at hm
            obtain ⟨-, -, -, -, hes⟩ := hm
            simp only [AbstractViewChangeVote.NodeEarlySendOk,
              AbstractViewChangeVote.proxy] at hes
            obtain ⟨-, -, hes, -⟩ := hes
            rw [AbstractLogView.nodeEarlySendOk_old]
            rw [hatr]
            refine ⟨hA.1,
                hA.2, by rw [hAn]; simpa [interpretNodeHelper] using hs0, ?_,
                          ?_⟩
            · exact (existsSent_aligns args.codec args.st).mpr (by
                simp only [AbstractViewChangeVote.summarize,
                           AbstractProtocol2ViewChange.state2] at hes
                exact of_decide_eq_true hes)
            · rw [hearly, hb]
              simp only [decide_eq_true_eq]
              refine ⟨h3.1,
                  h3.2, by rw [hn]; simpa using hs0, by
                            rw [hlen]; exact h3.1, hds, ?_⟩
              rw [hd, Option.get!_some]
              exact hpost
          · simp only [EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
            obtain ⟨rfl, rfl⟩ := hlk
            simp at hm
    · rintro (hs | hf | ⟨he, -⟩)
      · exact vc_nextNodeLocal_send _ _ _ _ _ hs
      · apply (vc_nextNodeLocal_send_isSome _ _ _ _ _).mpr
        right; left
        cases l with
        | timeout t =>
          simp only [AbstractProtocol2ViewChange.lockstep2,
            EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
          obtain ⟨rfl, rfl⟩ := hlk
          exact (first_send_agree args id ctx t hb n hn h3.1 _ a2 _).mpr hf
        | interrupt =>
          rw [AbstractLogView.nodeFirstSendOk_old]
              at hf; rw [hatr] at hf; exact hf.elim
        | message cr src msg ps =>
          rw [AbstractLogView.nodeFirstSendOk_old]
              at hf; rw [hatr] at hf; exact hf.elim
      · rw [AbstractLogView.nodeEarlySendOk_old] at he
        rw [hatr] at he
        cases l with
        | timeout t => exact he.elim
        | interrupt => exact he.elim
        | message cr src msg ps =>
          obtain ⟨-, -, -, -, he⟩ := he
          rw [hearly, hb] at he
          simp only [decide_eq_true_eq] at he
          obtain ⟨-, -, -, -, -, he⟩ := he
          rw [hd, Option.get!_some] at he
          exact he

theorem vc_nnl_send_value {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (d : Nat) (c : ViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractViewChangeVote.ExtraTransition Private)
    (h1 : st.node.send = none)
    (h2 : (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
        ⟨.local_ d c l, abs⟩).send.isSome) :
    let post := AbstractViewChangeVote.nextNodeLocal vv crypto codec st
      ⟨.local_ d c l, abs⟩
    post.send = some (if (c.getPrepareCertificate ()).isSome then c.getPrepareCertificate ()
      else if post.vproof.get!.2.2.isSome then
        some (post.vproof.get!.2.2.get!, post.vproof.get!.2.1) else none) := by
  intro post
  revert h2
  simp only [post]
  unfold AbstractViewChangeVote.nextNodeLocal
  cases l with
  | interrupt =>
    by_cases hw :
        AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
        ⟨.local_ d c .interrupt, abs⟩
    · simp only [hw, ↓reduceIte]
      cases c.interrupt () <;> simp_all
    · simp only [hw, ↓reduceIte, AbstractViewChangeVote.TimeoutOk]
      simp_all
  | timeout t =>
    have hw : ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
        ⟨EnumeratedNetwork.Transition.local_ d c (.timeout t), abs⟩ := by
      simp [AbstractViewChangeVote.InterruptWakeOk]
    simp only [hw, ↓reduceIte, apply_ite AbstractViewChangeVote.Node.send,
      apply_ite AbstractViewChangeVote.Node.vproof, h1]
    split_ifs <;> simp
  | message cr src msg ps =>
    have hw : ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
        ⟨EnumeratedNetwork.Transition.local_ d c (.message cr src msg ps), abs⟩ := by
      simp [AbstractViewChangeVote.InterruptWakeOk]
    have ht :
        ¬ AbstractViewChangeVote.TimeoutOk (Nonce := Nonce) st.node st.time
        ⟨EnumeratedNetwork.Transition.local_ d c (.message cr src msg ps), abs⟩ := by
      simp [AbstractViewChangeVote.TimeoutOk]
    simp only [hw, ht, ↓reduceIte, EnumeratedNetwork.transitionEvent,
      apply_ite AbstractViewChangeVote.Node.vproof,
        apply_ite AbstractViewChangeVote.Node.send]
    simp only [h1]
    intro hs
    obtain ⟨hC1, hs⟩ := ite_none_isSome hs
    obtain ⟨hC2, hs⟩ := ite_none_isSome hs
    obtain ⟨hE, -⟩ := ite_none_isSome hs
    simp only [ite_eq_left hC1, ite_eq_left hC2, ite_eq_left hE]

theorem vc_nnl_send_keep {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce)
    (h : st.node.send.isSome = true) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st tr).send =
      st.node.send := by
  obtain ⟨base, abs⟩ := tr
  have hfs : ¬ AbstractViewChangeVote.NodeFirstSendOk st ⟨base, abs⟩ := by
    intro hf; unfold AbstractViewChangeVote.NodeFirstSendOk at hf
    obtain ⟨-, hf⟩ := hf; split at hf <;> simp_all
  unfold AbstractViewChangeVote.nextNodeLocal
  cases base with
  | global g =>
     simp
      [AbstractViewChangeVote.InterruptWakeOk, AbstractViewChangeVote.TimeoutOk]
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      by_cases hw :
          AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨.local_ dest ctx .interrupt, abs⟩
      · simp only [hw, ↓reduceIte]
        cases ctx.interrupt () <;> rfl
      · simp only [hw, ↓reduceIte, AbstractViewChangeVote.TimeoutOk]
    | timeout t =>
      have hw :
          ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.timeout t), abs⟩ := by
        simp [AbstractViewChangeVote.InterruptWakeOk]
      simp only [hw, ↓reduceIte, hfs]
      split_ifs <;> rfl
    | message cr src msg ps =>
      have hw :
          ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractViewChangeVote.InterruptWakeOk]
      have ht :
          ¬ AbstractViewChangeVote.TimeoutOk (Nonce := Nonce) st.node st.time
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractViewChangeVote.TimeoutOk]
      have hn : st.node.send.isNone = false := by
        cases hs : st.node.send <;> simp_all
      simp only [hw, ht, ↓reduceIte, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractViewChangeVote.Node.send,
          AbstractViewChangeVote.NodeEarlySendOk, hn,
        Bool.false_eq_true, false_and, and_false, ite_self]

theorem viewChange_vote_certificate_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ dest _ _ => id =
                                   dest | .global _ => False)
    (h3 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :

    (concreteStepNode args id).vccert = (abstractStepNode args id).vccert := by
  have hav := adopted_vote_proof_step args id h1 h2 h3
  have hsent := viewChange_vote_sent_step args id h1 h2 h3
  cases hb : args.tr.base with
  | global g => rw [hb] at h2; exact h2.elim
  | local_ dest ctx l =>
    rw [hb] at h2
    subst h2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h3.2
    rw [concreteStepNode_next args id ctx l hb n hn, abstractStepNode_local args
      id ctx l hb n hn] at hav hsent ⊢
    have hatr : (abstractTransitionOf args).base = .local_ id ctx l := hb
    have hvpn : AbstractLogView.voteProofNext (interpretNodeHelper n)
        (abstractTransitionOf args) =
        ((next args).nodes[id]!.get!).second.vproof := by
      have e := hav
      simp only [interpretNodeHelper] at e
      rw [e]
      unfold AbstractLogView.nextNodeLocal
      rw [hatr]
      rfl
    have hS : ((next args).nodes[id]!.get!).second.send.isSome = true ↔
        (n.second.send.isSome = true ∨
          AbstractLogView.NodeFirstSendOk (abstractStateOf args)
            (abstractTransitionOf args) ∨
          (AbstractLogView.NodeEarlySendOk (abstractStateOf args)
            (abstractTransitionOf args) ∧
            ((next args).nodes[id]!.get!).second.vproof.isSome = true)) := by
      have e := hsent
      unfold AbstractLogView.nextNodeLocal at e
      rw [hatr] at e
      simp only at e
      rw [Bool.eq_iff_iff, decide_eq_true_iff, hvpn] at e
      simpa only [interpretNodeHelper] using e
    obtain ⟨q, hq, hqv, hr⟩ := honestQuery args h1 id ctx l hb h3
    have ht2e := (transition1_honest args id ctx l q h3 hr).2
    obtain ⟨c2, l2, ht2, hd⟩ := next_dest args id ctx l hb n hn
    have hc2 : c2 = (LogViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l)) q
          ctx).second := by
      obtain ⟨l3, hl3⟩ :=
        lockstep2_ctx args.codec id (LogViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l)) q ctx) l
      have := ht2; rw [ht2e] at this; simp only at this; rw [hl3] at this
      simp only [EnumeratedNetwork.Transition.local_.injEq] at this
      exact this.2.1.symm
    have hgp : c2.getPrepareCertificate () = (interpretNodeHelper n).pcert := by
      have := hqv.1
      simp only [AbstractEphemeralLog.spec, AbstractEphemeralLog.QueryValid]
          at this
      have hg := (AbstractEphemeralLog.getPrepareCertificateIsNodes_iff _ _ _).1
        this.2.2.2.2.2.2.1 (state1_honest args.st id h3)
      rw [state1_node, hn] at hg
      rw [hc2]
      simp only [LogViewImplementation.context,
        LogViewImplementation.viewChangeContext, interpretNodeHelper]
      simp only [Option.map_some, Option.get!_some] at hg
      exact hg
    unfold AbstractLogView.nextNodeLocal
    rw [hatr]
    simp only
    rw [hvpn]
    by_cases hs0 : n.second.send.isSome = true
    · rw [hd, Option.get!_some]
      simp only [interpretNodeHelper, hs0, ↓reduceIte]
      rw [vc_nnl_send_keep _ _ _ _ _ hs0]
      simp [AbstractViewChangeVote.proxy, hs0]
    · simp only [interpretNodeHelper] at hs0 ⊢
      simp only [hs0, Bool.false_eq_true, ↓reduceIte]
      by_cases hps : ((next args).nodes[id]!.get!).second.send.isSome = true
      · rw [ite_pos' ((hS.mp hps).resolve_left hs0)]
        have hv := hd
        rw [hd, Option.get!_some] at hps ⊢
        simp only at hps ⊢
        generalize AbstractProtocol2ViewChange.transition2 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st
          (restrictedTransition args) = T at ht2 hps ⊢
        obtain ⟨b2, a2⟩ := T
        simp only at ht2
        subst ht2
        rw [vc_nnl_send_value _ _ _ _ _ _ _ _
            (by simp only [AbstractViewChangeVote.proxy]; simpa using hs0) hps]
        have hvs := vc_nnl_send_vproof _ _ _ _ _ hps
          (by simp only [AbstractViewChangeVote.proxy]; simpa using hs0)
        rw [hgp]
        simp only [interpretNodeHelper, Option.isSome_some,
            Option.get!_some, true_and]
        clear hv hps hS hav hsent hvpn
        revert hvs
        generalize (_ : AbstractViewChangeVote.Node).vproof = V
        intro hvs
        rcases V with _ | ⟨vp, vv, vo⟩
        · exact absurd hvs (by simp)
        by_cases hp : n.first.pcert.isSome = true
        · obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.mp hp
          simp only [hpc]; rcases vo with _ | vo <;> simp
        · simp only [Option.not_isSome_iff_eq_none.mp hp]
          rcases vo with _ | vo <;> simp
      · rw [ite_neg' (fun h => hps (hS.mpr (Or.inr h)))]
        simp only [hps, Bool.false_eq_true, false_and, ↓reduceIte]

theorem viewChange_time_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)

    (h1 : match args.tr.base with | .local_ dest _ _ => id =
                                   dest | .global _ => False)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :

    (concreteStepNode args id).time = (abstractStepNode args id).time := by
  cases hb : args.tr.base with
  | global g => rw [hb] at h1; exact h1.elim
  | local_ dest ctx l =>
    rw [hb] at h1
    subst h1
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
    rw [concreteStepNode_next args id ctx l hb n hn, abstractStepNode_local args
        id ctx l hb n hn]
    obtain ⟨c2, l2, ht2, hd⟩ := next_dest args id ctx l hb n hn
    rw [hd, Option.get!_some]
    obtain ⟨c, hr⟩ := restrictedTransition_local args id ctx l hb
    have hlk :
        AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ id c l) =
        .local_ id c2 l2 := by
      rw [← transition2_honest args.codec _ args.st _ id c l hr h2]; exact ht2
    have hatr : (abstractTransitionOf args).base = .local_ id ctx l := hb
    simp only [interpretNodeHelper, vc_nextNodeLocal_time]
    unfold AbstractLogView.nextNodeLocal
    rw [hatr, ht2]
    cases l with
    | interrupt =>
      simp [AbstractProtocol2ViewChange.lockstep2] at hlk
      obtain ⟨rfl, rfl⟩ := hlk
      rfl
    | timeout t =>
      simp [AbstractProtocol2ViewChange.lockstep2] at hlk
      obtain ⟨rfl, rfl⟩ := hlk
      simp
        only [AbstractViewChangeVote.proxy, AbstractProtocol2ViewChange.state2,
        abstractStateOf, ProofBuilder.semiInterpretStateExtra]
      split_ifs <;> rfl
    | message cr src msg ps =>
      simp only [AbstractProtocol2ViewChange.lockstep2] at hlk
      split at hlk <;> (simp at hlk; obtain ⟨rfl, rfl⟩ := hlk; rfl)

theorem interrupt_gates_agree {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : QueryValidity args) (id : Nat) (ctx : LogViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ id ctx l)
    (h3 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :
    ∃ c1 l1, (AbstractProtocol2ViewChange.transition1 args.codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 args.st
      (restrictedTransition args)).base = .local_ id c1 l1 ∧
        c1.unseal_ = ctx.unseal_ ∧
      (AbstractEphemeralLog.ValidContextInterrupt c1 ↔
        AbstractLogView.ValidContextInterrupt (abstractTransitionOf args)) := by
  obtain ⟨q, hq, hqv, hr⟩ := honestQuery args h1 id ctx l hb h3
  have ht1e := (transition1_honest args id ctx l q h3 hr).1
  obtain ⟨l1, el1⟩ :=
    lockstep1_local args.codec id (LogViewImplementation.context args.codec
    (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l)) q ctx) l
  refine ⟨_, l1, by rw [ht1e, el1], rfl, ?_⟩
  have hatr : (abstractTransitionOf args).base = .local_ id ctx l := hb
  unfold AbstractLogView.ValidContextInterrupt
      AbstractEphemeralLog.ValidContextInterrupt
  rw [hatr]
  simp only [LogViewImplementation.context,
      LogViewImplementation.ephemeralLogInterrupt]
  cases l with
  | interrupt =>
    simp only [EnumeratedNetwork.transitionEvent, true_implies]
    cases ctx.interrupt () <;> simp
  | timeout t => simp [EnumeratedNetwork.transitionEvent]
  | message cr src msg ps =>
    simp only [EnumeratedNetwork.transitionEvent, false_implies, iff_true]
    have hvc := hqv.2
    simp only [AbstractViewChangeVote.spec, AbstractViewChangeVote.QueryValid,
      AbstractViewChangeVote.QueryValidHelper] at hvc
    have hv2 : id < (AbstractProtocol2ViewChange.state2 args.st).nodes.length ∧
        (AbstractProtocol2ViewChange.state2 args.st).nodes[id]!.isSome =
          true := by
      rw [state2_nodes_length, state2_node, Option.isSome_map]; exact h3
    obtain ⟨hne, -⟩ := (forall_honestNode_iff_get! _ _ _).1 hvc.2.1 hv2
    rw [hb] at hne
    simp only [EnumeratedNetwork.transitionEvent] at hne
    by_cases hvw : (q.second.nowEnterView
        (LogViewImplementation.checkCertificate q.second.getView
        q.first.checkPrepareCertificate ctx.checkEarlierPrepareCertificate)
        (LogViewAPI.checkViewProof ctx.unseal_) ()).isSome = true
    · simp only [hvw, Bool.true_and, ↓reduceIte]
      obtain ⟨hiff, hget⟩ := hne _ (LogViewAPI.checkViewProof ctx.unseal_)
      obtain ⟨hn0, hacc⟩ := hiff.mp hvw
      have hg := hget hvw
      simp only [AbstractViewChangeVote.AcceptVote] at hacc
      obtain ⟨-, -, -, hme⟩ := hacc
      have := hme.1 hn0
      simp only [LogViewAPI.checkViewProof, RuntimeLibrary.futureOptionBool]
          at this
      simp only [hg]
      exact ⟨this, trivial⟩
    · simp [hvw]

theorem adopted_viewProof_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (hcx : ViewContextStep args)
    (id : NodeID)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ dest _ _ => id =
                                   dest | .global _ => False)
    (h3 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :

    (concreteStepNode args id).vproof = (abstractStepNode args id).vproof ∧
    (let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)
     let tr1 := AbstractProtocol2ViewChange.transition1 args.codec
       vx.ctx0 args.st (restrictedTransition args)
     match tr1.base with
     | .local_ _ ctx1 _ =>
       (AbstractEphemeralLog.ValidContextInterrupt ctx1 ↔
         AbstractLogView.ValidContextInterrupt (abstractTransitionOf args))
     | .global _ => True) := by
  cases hb : args.tr.base with
  | global g => rw [hb] at h2; exact h2.elim
  | local_ dest ctx l =>
    rw [hb] at h2
    subst h2
    obtain ⟨c1, l1, ht1, hu, hg⟩ := interrupt_gates_agree args h1 id ctx l hb h3
    refine ⟨?_, by simp only; rw [ht1]; exact hg⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h3.2
    rw [concreteStepNode_next args id ctx l hb n hn, abstractStepNode_local args
        id ctx l hb n hn]
    obtain ⟨hlen, -, hds, heb⟩ := step_nodes args id ctx l hb h3
    have hatr : (abstractTransitionOf args).base = .local_ id ctx l := hb
    have hpost : (abstractTransitionOf args).abs.vproof =
        ((next args).nodes[id]!.get!).first.vproof.map (·.1) := by
      simp only [abstractTransitionOf, interpretTransition, hb, hlen,
        h3.1, hds, and_self, ↓reduceIte]
    unfold AbstractLogView.nextNodeLocal
    rw [hatr]
    simp only [interpretNodeHelper]
    rw [hpost, heb, hn, Option.get!_some]
    unfold AbstractEphemeralLog.nextNodeLocal
    rw [ht1]
    simp only
    rw [hu]
    by_cases hv0 : n.first.vproof.isSome = true
    · simp only [hv0, ↓reduceIte]
    · simp only [hv0, Bool.false_eq_true, ↓reduceIte]
      have hnone : n.first.vproof = none := by simpa using hv0
      simp only [hnone]
      split_ifs with hw <;> simp_all

theorem commit_certificate_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ dest _ _ => id =
                                   dest | .global _ => False)
    (h3 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :

    (concreteStepNode args id).ccert = (abstractStepNode args id).ccert ∧
    (concreteStepNode args id).vcommit = (abstractStepNode args id).vcommit ∧
    (concreteStepNode args id).ventry = (abstractStepNode args id).ventry := by
  cases hb : args.tr.base with
  | global g => rw [hb] at h2; exact h2.elim
  | local_ dest ctx l =>
    rw [hb] at h2
    subst h2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h3.2
    have hcf := commitFields_agree args h1 id ctx l hb h3
    simp only [hn, Option.get!_some] at hcf
    rw [concreteStepNode_next args id ctx l hb n hn, abstractStepNode_local args
        id ctx l hb n hn]
    obtain ⟨-, -, -, heb⟩ := step_nodes args id ctx l hb h3
    have hatr : (abstractTransitionOf args).base = .local_ id ctx l := hb
    unfold AbstractLogView.nextNodeLocal
    rw [hatr]
    simp only
    rw [hcf]
    simp only [interpretNodeHelper]
    rw [heb, hn, Option.get!_some]
    exact ⟨rfl, rfl, rfl⟩

theorem vc_nnl_start_none {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce)
    (h : st.node.vproof = none) :
    let post := AbstractViewChangeVote.nextNodeLocal vv crypto codec st tr
    (post.vproof.isSome = true → post.start = st.node.time ∧ post.time =
        st.node.time) ∧
    (post.vproof = none → post.start = st.node.start) := by
  intro post
  simp only [post]
  obtain ⟨base, abs⟩ := tr
  unfold AbstractViewChangeVote.nextNodeLocal
  cases base with
  | global g =>
     simp
      [AbstractViewChangeVote.InterruptWakeOk, AbstractViewChangeVote.TimeoutOk,
      h]
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      by_cases hw :
          AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨.local_ dest ctx .interrupt, abs⟩
      · simp only [hw, ↓reduceIte]
        cases ctx.interrupt () <;> simp_all
      · simp only [hw, ↓reduceIte, AbstractViewChangeVote.TimeoutOk]
        simp_all
    | timeout t =>
      have hw :
          ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.timeout t), abs⟩ := by
        simp [AbstractViewChangeVote.InterruptWakeOk]
      simp only [hw, ↓reduceIte, apply_ite AbstractViewChangeVote.Node.vproof,
        apply_ite AbstractViewChangeVote.Node.start,
          apply_ite AbstractViewChangeVote.Node.time]
      split_ifs <;> simp_all
    | message cr src msg ps =>
      have hw :
          ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractViewChangeVote.InterruptWakeOk]
      have ht :
          ¬ AbstractViewChangeVote.TimeoutOk (Nonce := Nonce) st.node st.time
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractViewChangeVote.TimeoutOk]
      simp only [hw, ht, ↓reduceIte, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractViewChangeVote.Node.vproof,
          apply_ite AbstractViewChangeVote.Node.start,
        apply_ite AbstractViewChangeVote.Node.time]
      split_ifs <;> simp_all

theorem start_field_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ dest _ _ => id =
                                   dest | .global _ => False)
    (h3 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :

    (concreteStepNode args id).start = (abstractStepNode args id).start := by
  have hav := adopted_vote_proof_step args id h1 h2 h3
  have htm := viewChange_time_step args id h2 h3
  cases hb : args.tr.base with
  | global g => rw [hb] at h2; exact h2.elim
  | local_ dest ctx l =>
    rw [hb] at h2
    subst h2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h3.2
    rw [concreteStepNode_next args id ctx l hb n hn, abstractStepNode_local args
      id ctx l hb n hn] at hav htm ⊢
    have hatr : (abstractTransitionOf args).base = .local_ id ctx l := hb
    have hform : (AbstractLogView.nextNodeLocal
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto
        args.codec (abstractStateOf args) (abstractTransitionOf args) id
        (interpretNodeHelper n)).start =
        if (interpretNodeHelper n).vcproof.isNone = true ∧
            (AbstractLogView.nextNodeLocal
              ((interpretPrivateCall args.pcall0) args.codec) args.crypto
              args.codec (abstractStateOf args) (abstractTransitionOf args) id
              (interpretNodeHelper n)).vcproof.isSome = true
        then (AbstractLogView.nextNodeLocal
               ((interpretPrivateCall args.pcall0) args.codec) args.crypto
              args.codec (abstractStateOf args) (abstractTransitionOf args) id
              (interpretNodeHelper n)).time
        else (interpretNodeHelper n).start := by
      unfold AbstractLogView.nextNodeLocal
      rw [hatr]
    rw [hform, ← hav, ← htm]
    obtain ⟨c2, l2, ht2, hd⟩ := next_dest args id ctx l hb n hn
    rw [hd, Option.get!_some]
    simp only [interpretNodeHelper]
    by_cases hvp : n.second.vproof.isSome = true
    · obtain ⟨e1, e2⟩ := vc_nextNodeLocal_vproof (args.pcall0.second
        (AbstractProtocol2ViewChange.codec2 args.codec)) args.crypto
        (AbstractProtocol2ViewChange.codec2 args.codec)
        (AbstractViewChangeVote.proxy
          (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
          (AbstractProtocol2ViewChange.state2 args.st)
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ id c2 l2))
            n.second) _ hvp
      rw [ite_neg'
          (fun h => by rw [Option.isNone_iff_eq_none] at h; simp [h.1] at hvp),
          e2]
      rfl
    · have hnone : n.second.vproof = none := by simpa using hvp
      obtain ⟨k1, k2⟩ := vc_nnl_start_none
        (args.pcall0.second (AbstractProtocol2ViewChange.codec2
        args.codec)) args.crypto (AbstractProtocol2ViewChange.codec2 args.codec)
        (AbstractViewChangeVote.proxy
          (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
          (AbstractProtocol2ViewChange.state2 args.st)
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ id c2 l2))
            n.second) _ hnone
      simp only [hnone, Option.isNone_none, true_and]
      split_ifs with hps
      · rw [(k1 hps).1, (k1 hps).2]
      · rw [k2 (by simpa using hps)]; rfl

theorem vc_nnl_recv {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (d : Nat) (c : ViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractViewChangeVote.ExtraTransition Private) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
      ⟨.local_ d c l, abs⟩).recv = true ↔ st.node.recv = true ∨
      (match l with
       | .message _cr src msg ps =>
         AbstractViewChangeVote.MessageReceiveOk vv codec st.size
           st.xz.msent st.extra.priv st.node st.snode d
             (.message msg (EnumeratedNetwork.signMessages crypto ps src))
           c.checkPrepareCertificate c.checkViewProof
       | _ => False) := by
  unfold AbstractViewChangeVote.nextNodeLocal
  cases l with
  | interrupt =>
    by_cases hw :
        AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
        ⟨.local_ d c .interrupt, abs⟩
    · simp only [hw, ↓reduceIte]
      cases c.interrupt () <;> simp
    · simp only [hw, ↓reduceIte, AbstractViewChangeVote.TimeoutOk]
      simp
  | timeout t =>
    have hw : ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
        ⟨EnumeratedNetwork.Transition.local_ d c (.timeout t), abs⟩ := by
      simp [AbstractViewChangeVote.InterruptWakeOk]
    simp only [hw, ↓reduceIte, apply_ite AbstractViewChangeVote.Node.recv]
    split_ifs <;> simp
  | message cr src msg ps =>
    have hw : ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
        ⟨EnumeratedNetwork.Transition.local_ d c (.message cr src msg ps), abs⟩ := by
      simp [AbstractViewChangeVote.InterruptWakeOk]
    have ht :
        ¬ AbstractViewChangeVote.TimeoutOk (Nonce := Nonce) st.node st.time
        ⟨EnumeratedNetwork.Transition.local_ d c (.message cr src msg ps), abs⟩ := by
      simp [AbstractViewChangeVote.TimeoutOk]
    simp only [hw, ht, ↓reduceIte, EnumeratedNetwork.transitionEvent,
      apply_ite AbstractViewChangeVote.Node.recv]
    split_ifs <;> simp_all [AbstractViewChangeVote.MessageReceiveOk]
    intro hd hv hs _ hmo
    exact absurd hmo.1 (by simp_all)

theorem new_view_receive_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ dest _ _ => id =
                                   dest | .global _ => False)
    (h3 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :

    (concreteStepNode args id).nvrecv = (abstractStepNode args id).nvrecv := by
  cases hb : args.tr.base with
  | global g => rw [hb] at h2; exact h2.elim
  | local_ dest ctx l =>
    rw [hb] at h2
    subst h2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h3.2
    have hal := enter_view_check_aligns args h1 (by rw [hb]; trivial)
        (by rw [hb]; exact h3)
    rw [concreteStepNode_next args id ctx l hb n hn, abstractStepNode_local args
        id ctx l hb n hn]
    have hatr : (abstractTransitionOf args).base = .local_ id ctx l := hb
    obtain ⟨q, hq, hqv, hr⟩ := honestQuery args h1 id ctx l hb h3
    have ht2e := (transition1_honest args id ctx l q h3 hr).2
    obtain ⟨c2, l2, ht2, hd⟩ := next_dest args id ctx l hb n hn
    have hlk : AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ id
        (LogViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l)) q ctx) l) =
            .local_ id c2 l2 := by
      have := ht2; rw [ht2e] at this; exact this
    simp only at hal
    rw [hb, ht2] at hal
    simp only at hal
    have hcc : c2.checkPrepareCertificate =
        checkPrepareCertificate args.st.extra.second.params.view
        args.st.extra.first.priv (applyCodec args.pcall0 args.codec).first.certx
        ctx.checkEarlierPrepareCertificate := by
      funext cert; ext u : 2
      cases u
      exact hal cert
    unfold AbstractLogView.nextNodeLocal
    rw [hatr]
    simp only
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [interpretNodeHelper]
    rw [hd, Option.get!_some]
    simp only
    generalize AbstractProtocol2ViewChange.transition2 args.codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 args.st
      (restrictedTransition args) = T at ht2 ⊢
    obtain ⟨b2, a2⟩ := T
    simp only at ht2
    subst ht2
    rw [vc_nnl_recv]
    simp only [AbstractViewChangeVote.proxy]
    cases l with
    | interrupt =>
      simp only [AbstractProtocol2ViewChange.lockstep2,
        EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
      obtain ⟨rfl, rfl⟩ := hlk
      simp [AbstractLogView.NewViewReceiveTransitionOk, EnumeratedNetwork.transitionEvent]
    | timeout t =>
      simp only [AbstractProtocol2ViewChange.lockstep2,
        EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
      obtain ⟨rfl, rfl⟩ := hlk
      simp [AbstractLogView.NewViewReceiveTransitionOk, EnumeratedNetwork.transitionEvent]
    | message cr src msg ps =>
      simp only [AbstractProtocol2ViewChange.lockstep2] at hlk
      cases hdec : args.codec.dec msg with
      | none =>
        simp only [hdec, EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
        obtain ⟨rfl, rfl⟩ := hlk
        simp
          [AbstractLogView.NewViewReceiveTransitionOk, EnumeratedNetwork.transitionEvent,
          interpretPrivateCall, interpretEnterNewView, hdec]
      | some m =>
        cases m with
        | first b =>
          simp only [hdec, EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
          obtain ⟨rfl, rfl⟩ := hlk
          simp [AbstractLogView.NewViewReceiveTransitionOk,
            EnumeratedNetwork.transitionEvent,
            interpretPrivateCall, interpretEnterNewView, hdec]
        | second v =>
          simp only [hdec, EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
          obtain ⟨rfl, rfl⟩ := hlk
          apply or_congr_right
          simp only [EnumeratedNetwork.transitionEvent] at hcc
          have hc2 : SumCodec2View.codec2 args.codec =
              AbstractProtocol2ViewChange.codec2 args.codec := rfl
          have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
          have hms := majoritySent_aligns args.st.nodes
          simp only [AbstractLogView.NewViewReceiveTransitionOk,
            EnumeratedNetwork.transitionEvent,
            interpretPrivateCall, interpretEnterNewView, hdec, hcc,
              abstractStateOf,
            ProofBuilder.semiInterpretStateExtra, interpretExtra,
              interpretPrivate,
            AbstractProtocol2ViewChange.state2, applyCodec, hc2, ← hl2, hn,
              Option.get!_some,
            h3.1, true_and, and_true, AbstractViewChangeVote.summarize]
          generalize hvt : (args.pcall0.second
            (AbstractProtocol2ViewChange.codec2 args.codec)).vote msg
            (EnumeratedNetwork.signMessages args.crypto ps src) = vt
          simp only [AbstractViewChangeVote.MessageReceiveOk, hvt]
          have hd2 :
              ((AbstractProtocol2ViewChange.codec2 args.codec).dec msg).isSome =
              true := by
            simp [AbstractProtocol2ViewChange.codec2,
              AbstractProtocol2ViewChange.decode2, SumCodec2View.decode2, hdec]
          simp only [hd2, hdec, Option.isSome_some, true_and,
            LogViewImplementation.context,
            LogViewImplementation.viewChangeContext]
          by_cases hv : vt.isSome = true
          · by_cases hs : vt.get!.src < args.st.nodes.length
            · have hsn : (if (if vt.isSome = true then vt.get!.src else 0) <
                  args.st.nodes.length then
                  (AbstractProtocol2ViewChange.nodes2 args.st.nodes)[if
                      vt.isSome = true then
                    vt.get!.src else 0]! else none) =
                  (match args.st.nodes[vt.get!.src]! with
                   | some n => some n.second
                   | none => none) := by
                simp only [hv, ↓reduceIte, hs, nodes2_getElem!]
                cases args.st.nodes[vt.get!.src]! <;> rfl
              rw [hsn]
              simp only [hv, hs, true_and]
              rw [ite_pos' trivial]
              have hX : decide (AbstractViewChangeVote.MajoritySent
                  (AbstractProtocol2ViewChange.nodes2 args.st.nodes)) = true ↔
                  decide (MajorityViewChangeSent args.st.nodes) = true := by
                rw [decide_eq_true_iff, decide_eq_true_iff]; exact hms.symm
              constructor
              · rintro ⟨e1, e2, e3, e4⟩
                rw [ite_pos' ⟨hX.mp e1, e2, e3, e4⟩]
                exact e4
              · intro h
                split_ifs at h with hc
                · exact ⟨hX.mpr hc.1, hc.2⟩
                · simp at h
            · simp [hv, hs]
          · simp [hv]

theorem node_step_elsewhere {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)

    (h1 : match args.tr.base with | .local_ dest _ _ => id ≠
                                   dest | .global _ => False) :

    let vx :=
        cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
    ∀ node, (vx.node' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args) id node = node := by
  intro vx node
  cases hb : args.tr.base with
  | global g => rw [hb] at h1; exact h1.elim
  | local_ dest ctx l =>
    rw [hb] at h1
    obtain ⟨c, hr⟩ := restrictedTransition_local args dest ctx l hb
    exact node_step_other args dest c l hr id h1 node

theorem prepare_fields_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID) (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ dest _ _ => id =
                                   dest | .global _ => False)
    (h3 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :
    (concreteStepNode args id).pcert = (abstractStepNode args id).pcert := by
  cases hb : args.tr.base with
  | global g => rw [hb] at h2; exact h2.elim
  | local_ dest ctx l =>
    rw [hb] at h2
    subst h2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h3.2
    rw [concreteStepNode_next args id ctx l hb n hn, abstractStepNode_local args
        id ctx l hb n hn]
    obtain ⟨-, -, -, heb⟩ := step_nodes args id ctx l hb h3
    obtain ⟨q, hq, hqv, hr⟩ := honestQuery args h1 id ctx l hb h3
    have ht1e := (transition1_honest args id ctx l q h3 hr).1
    obtain ⟨l1, el1⟩ :=
      lockstep1_local args.codec id (LogViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l)) q ctx) l
    have hatr : (abstractTransitionOf args).base = .local_ id ctx l := hb
    unfold AbstractLogView.nextNodeLocal
    rw [hatr]
    simp only [interpretNodeHelper]
    rw [heb, hn, Option.get!_some]
    unfold AbstractEphemeralLog.nextNodeLocal
    rw [ht1e]
    simp only [el1]
    have hnp : (abstractTransitionOf args).abs.nprepare =
        args.tr.abs.first.nprepare := rfl
    have hcx : ∀ c, (interpretPrivateCall args.pcall0 args.codec).pcertx
        (abstractStateOf args).extra.priv c =
        (args.pcall0.first (SumCodec2View.codec1 args.codec)).certx
          (AbstractProtocol2ViewChange.state1 args.st).extra.priv c :=
            fun _ => rfl
    rw [hnp]
    simp only [hcx]

theorem node_step_at_dest {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (hcx : ViewContextStep args) (id : NodeID)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ dest _ _ => id =
                                   dest | .global _ => False)
    (h3 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :

    let vx :=
        cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
    let node := args.st.nodes[id]!.get!
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition LogViewAPI.Context Nonce
        (AbstractLogView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    interpretNodeHelper ((vx.node' args.crypto args.codec args.pcall0) args.st
      (restrictedTransition args) id node) =
      AbstractLogView.nextNode ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec ast atr id (interpretNodeHelper node) := by
  intro vx node ast atr
  show concreteStepNode args id = abstractStepNode args id
  have e1 := viewChange_vote_sent_step args id h1 h2 h3
  have e2 := viewChange_vote_certificate_step args id h1 h2 h3
  have e3 := start_field_step args id h1 h2 h3
  have e4 := viewChange_time_step args id h2 h3
  have e5 := new_view_receive_step args id h1 h2 h3
  have e6 := (adopted_viewProof_step args hcx id h1 h2 h3).1
  have e7 := commit_certificate_step args id h1 h2 h3
  have e8 := adopted_vote_proof_step args id h1 h2 h3
  have e9 := prepare_fields_step args id h1 h2 h3
  generalize concreteStepNode args id = C at *
  generalize abstractStepNode args id = A at *
  cases C
  cases A
  simp only at e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [e1, e2, e3, e4, e5, e6, e7.1, e7.2.1, e7.2.2, e8, e9]

theorem traversal_transition_node {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option LogViewAPI.Parameters)) :
    let cparams := ProofBuilder.mapParams LogViewImplementation.pp aparams
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsTransitionNode
      crypto codec vx.ctx0
      LogViewImplementation.context (Invar pcall0) interpretExtra interpretNode
      (interpretTransition pcall0 cparams) (vx.extra' crypto codec pcall0)
      (AbstractLogView.nextBase (interpretPrivateCall pcall0 codec) crypto
          codec) (vx.node' crypto codec pcall0)
      (AbstractLogView.nextNode (interpretPrivateCall pcall0 codec) crypto
          codec) vx.Tickp (vx.Qyp crypto codec pcall0)
      (AbstractLogView.HonestContextStep (interpretPrivateCall pcall0 codec)) :=
        by
  intro cparams vx st tr qy id h
  let args : NextArgs M1 M2 P1 P2 Nonce :=
      ⟨crypto, cparams, codec, pcall0, st, tr, qy⟩
  obtain ⟨-, hqv, hil, his, hcs⟩ := h
  have hcx : ViewContextStep args := hcs
  have hq : QueryValidity args := hqv
  dsimp only
  generalize hn : st.nodes[id]!.get his = n
  have hnode : st.nodes[id]! = some n := by rw [← hn]; simp
  have hg : st.nodes[id]!.get! = n := by rw [hnode]; rfl
  split
  · rfl
  next dest ctx l htb =>
    by_cases hid : id = dest
    · subst hid
      have := node_step_at_dest args hcx id hq (by show (match tr.base with
        | .local_ dest _ _ => id = dest | .global _ =>
                                                False); rw [htb]) ⟨hil, his⟩
      simp only [args, hg] at this
      exact this
    · have he := node_step_elsewhere args id (by show (match tr.base with
        | .local_ dest _ _ => id ≠ dest | .global _ =>
                                                  False); rw [htb]; exact hid) n
      have he' : (vx.node' crypto codec pcall0) st
          { base := ProofBuilder.restrictTransition
              LogViewImplementation.context crypto codec
              vx.ctx0 qy tr.base, abs := tr.abs } id n = n := he
      show interpretNodeHelper _ = _
      rw [he']
      simp only [AbstractLogView.nextNode, htb, hid, ↓reduceIte]
      rfl

theorem abstract_nodes_next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (hcx : ViewContextStep args) (h1 : QueryValidity args)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    (abstractStateOf args).nodes.set dest (some (AbstractLogView.nextNodeLocal
      ((interpretPrivateCall args.pcall0) args.codec) args.crypto args.codec
        (abstractStateOf args) (abstractTransitionOf args) dest
        (abstractStateOf args).nodes[dest]!.get!)) =
    ProofBuilder.semiInterpretNodes interpretNode args.codec (next args) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  have hnd := node_step_at_dest args hcx dest h1 (by rw [hb]) hv
  simp only [hn, Option.get!_some] at hnd
  have hAn : (abstractStateOf args).nodes[dest]!.get! =
      interpretNodeHelper n := by
    rw [abstractStateOf_node_get args dest hv.2, hn]; rfl
  have hlen := next_nodes_length args
  apply list_ext_getElem!
  · rw [List.length_set, abstractStateOf_nodes_length,
      ProofBuilder.semiInterpretNodes_spec interpretNode args.codec
        (next args), hlen]
  · intro i
    rw [semiInterpretNodes_getElem!]
    by_cases hi : i = dest
    · subst hi
      rw [getElem!_set_self' _ _ _
        (by rw [abstractStateOf_nodes_length]; exact hv.1),
        next_nodes_local args i ctx l hb i, hn, hAn]
      simp only [Option.map_some, Option.some.injEq]
      rw [hnd]
      unfold AbstractLogView.nextNode
      split_ifs with hc
      · rfl
      · exact absurd (by rw [hb]) hc
    · rw [getElem!_set_ne' _ _ _ _ hi, abstractStateOf_node,
          next_other args dest ctx l hb i hi]

theorem lv_nextExtra_vdeadline {Private Message Nonce : Type}
    (pcall : Codec.Bytes Message → AbstractLogView.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractLogView.State Private)
    (tr : AbstractLogView.Transition Private Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) :
    (AbstractLogView.nextExtra (pcall codec) crypto codec st tr).vdeadline =
      AbstractLogView.nextViewDeadline (pcall codec) crypto codec st tr
        (AbstractLogView.nextExtra (pcall codec) crypto codec st
            tr).vstable := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  rfl

private def ViewDeadlineRulesStmt
    {P : Type} (stable pstable' : Bool) (time delay duration : Nat)
    (dl0 : Option Nat) (maj maj' delivered' : Bool)
    (tr2 : AbstractViewChangeVote.ExtraTransition P) : Prop :=
  (maj = true → maj' = true) →
  (dl0.isSome = true → dl0.get! ≤ time + (delay + 1) + (delay + 1)) →
  (maj = false → dl0 = none) →
  ∀ D : Option Nat, D = AbstractViewChangeVote.nextDeadline stable pstable'
    time delay duration dl0 maj maj' delivered' tr2 →
  D = (if delivered' = true then none
         else if stable = true ∧ pstable' = true ∧ maj = true ∧
             dl0.isSome = true then
           some (if D.isSome = true ∧ time ≤ D.get! ∧
               D.get! ≤ dl0.get! then D.get! else dl0.get!)
         else if stable = true ∧ pstable' = true ∧
               ¬ maj = true ∧ maj' = true then
           some (if D.isSome = true ∧ time ≤ D.get! ∧ D.get! ≤ time +
             (delay + 1) + (delay + 1)
             then D.get! else time)
         else if ¬ maj' = true then none
         else if D.isSome = true then
           (if dl0.isSome = true ∧
               dl0.get! < (if D.isSome = true ∧ time ≤ D.get! ∧
                 D.get! ≤ time + (delay + 1) + (delay + 1) then D.get!
                 else if dl0.isSome = true then dl0.get! else time)
            then dl0
            else some (if D.isSome = true ∧ time ≤ D.get! ∧
                 D.get! ≤ time + (delay + 1) + (delay + 1) then D.get!
                 else if dl0.isSome = true then dl0.get! else time))
         else D)

private theorem view_deadline_rules_minor
    {P : Type} (stable pstable' : Bool) (time delay duration : Nat)
    (dl0 : Option Nat) (maj' delivered' : Bool)
    (tr2 : AbstractViewChangeVote.ExtraTransition P) :
    ViewDeadlineRulesStmt stable pstable' time delay duration dl0 false
      maj' delivered' tr2 := by
  unfold ViewDeadlineRulesStmt
  intro hm hd hn D hD
  unfold AbstractViewChangeVote.nextDeadline
      AbstractViewChangeVote.ValidAcquireDeadline at hD
  unfold Time at *
  cases delivered'
  swap
  · simp only [↓reduceIte] at hD ⊢; exact hD
  cases stable <;> cases maj' <;>
    simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.not_false, Bool.not_true, ↓reduceIte,
      not_false_eq_true, imp_false, forall_const, IsEmpty.forall_iff] at hm hn
                                                                          hD <;>
    (try subst hn) <;>
    cases pstable' <;>
    (try simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true,
      ↓reduceIte] at hD) <;>
    cases hw : tr2.deadline <;>
    simp only [hw, Option.isSome_none, Option.isSome_some, Option.get!_some,
      Bool.false_eq_true,
      false_and, true_and, ↓reduceIte, IsEmpty.forall_iff] at hd hD <;>
    (try split_ifs at hD) <;> subst hD <;>
    (try simp only [Option.isSome_none, Option.isSome_some, Option.get!_some,
      Bool.false_eq_true,
      false_and, and_false, true_and, and_true, ↓reduceIte, not_true_eq_false,
      not_false_eq_true]) <;>
    (try split_ifs) <;>
    (try simp only at *)

private theorem view_deadline_rules_major_stable
    {P : Type} (pstable' : Bool) (time delay duration : Nat)
    (dl0 : Option Nat) (maj' delivered' : Bool)
    (tr2 : AbstractViewChangeVote.ExtraTransition P) :
    ViewDeadlineRulesStmt true pstable' time delay duration dl0 true
      maj' delivered' tr2 := by
  unfold ViewDeadlineRulesStmt
  intro hm hd _ D hD
  obtain rfl := hm rfl
  unfold AbstractViewChangeVote.nextDeadline
      AbstractViewChangeVote.ValidAcquireDeadline at hD
  unfold Time at *
  cases delivered'
  swap
  · simp only [↓reduceIte] at hD ⊢; exact hD
  simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true,
    Bool.true_and, Bool.not_true, ↓reduceIte] at hD
  cases pstable' <;>
    (try simp only [Bool.false_eq_true, Bool.false_and, Bool.true_and,
      ↓reduceIte] at hD) <;>
    cases hw : tr2.deadline <;> (try cases dl0) <;>
    simp only [hw, Option.isSome_none, Option.isSome_some, Option.get!_some,
      Bool.false_eq_true,
      false_and, true_and, ↓reduceIte, forall_const, IsEmpty.forall_iff] at hd
                                                                             hD
                                                                             <;>
    (try split_ifs at hD) <;> subst hD <;>
    (try simp only [Option.isSome_none, Option.isSome_some, Option.get!_some,
      Bool.false_eq_true, false_and, and_false, true_and, and_true, ↓reduceIte,
        not_true_eq_false]) <;>
    (try split_ifs) <;>
    (try simp only at *)

private theorem view_deadline_rules_major_unstable
    {P : Type} (pstable' : Bool) (time delay duration : Nat)
    (dl0 : Option Nat) (maj' delivered' : Bool)
    (tr2 : AbstractViewChangeVote.ExtraTransition P) :
    ViewDeadlineRulesStmt false pstable' time delay duration dl0 true
      maj' delivered' tr2 := by
  unfold ViewDeadlineRulesStmt
  intro hm hd _ D hD
  obtain rfl := hm rfl
  unfold AbstractViewChangeVote.nextDeadline
      AbstractViewChangeVote.ValidAcquireDeadline at hD
  unfold Time at *
  cases delivered'
  swap
  · simp only [↓reduceIte] at hD ⊢; exact hD
  simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true,
    Bool.false_and, Bool.not_true, ↓reduceIte] at hD
  cases pstable' <;> cases hw : tr2.deadline <;> (try cases dl0) <;>
    simp only [hw, Option.isSome_none, Option.isSome_some, Option.get!_some,
      Bool.false_eq_true,
      false_and, true_and, ↓reduceIte, forall_const, IsEmpty.forall_iff] at hd
                                                                             hD
                                                                             <;>
    (try split_ifs at hD) <;> subst hD <;>
    (try simp only [Option.isSome_none, Option.isSome_some, Option.get!_some,
      Bool.false_eq_true, false_and, and_false, true_and, and_true, ↓reduceIte,
        not_true_eq_false]) <;>
    (try split_ifs) <;>
    (try simp only at *)

theorem view_deadline_rules_agree {P : Type} (stable pstable' : Bool)
    (time delay duration : Nat) (dl0 : Option Nat) (maj maj' delivered' : Bool)
    (tr2 : AbstractViewChangeVote.ExtraTransition P)
    (hm : maj = true → maj' = true)
    (hd : dl0.isSome = true → dl0.get! ≤ time + (delay + 1) + (delay + 1))
    (hn : maj = false → dl0 = none) (D : Option Nat)
    (hD : D = AbstractViewChangeVote.nextDeadline stable pstable' time
      delay duration dl0 maj maj' delivered' tr2) :
    D = (if delivered' = true then none
       else if stable = true ∧ pstable' = true ∧ maj = true ∧
           dl0.isSome = true then
         some (if D.isSome = true ∧ time ≤ D.get! ∧
             D.get! ≤ dl0.get! then D.get! else dl0.get!)
       else if stable = true ∧ pstable' = true ∧ ¬ maj = true ∧ maj' = true then
         some (if D.isSome = true ∧ time ≤ D.get! ∧ D.get! ≤ time +
           (delay + 1) + (delay + 1)
           then D.get! else time)
       else if ¬ maj' = true then none
       else if D.isSome = true then
         (if dl0.isSome = true ∧
             dl0.get! < (if D.isSome = true ∧ time ≤ D.get! ∧
               D.get! ≤ time + (delay + 1) + (delay + 1) then D.get!
               else if dl0.isSome = true then dl0.get! else time)
          then dl0
          else some (if D.isSome = true ∧ time ≤ D.get! ∧
               D.get! ≤ time + (delay + 1) + (delay + 1) then D.get!
               else if dl0.isSome = true then dl0.get! else time))
       else D) := by
  have key : ViewDeadlineRulesStmt stable pstable' time delay
      duration dl0 maj maj' delivered' tr2 := by
    cases maj
    · exact view_deadline_rules_minor stable pstable' time delay duration
        dl0 maj' delivered' tr2
    · cases stable
      · exact view_deadline_rules_major_unstable pstable' time delay
          duration dl0 maj' delivered' tr2
      · exact view_deadline_rules_major_stable pstable' time delay
          duration dl0 maj' delivered' tr2
  exact key hm hd hn D hD

theorem log_view_deadline_field {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (hcx : ViewContextStep args)

    (h1 : InvarAt args.st)
    (h2 : QueryValidity args)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => True) :

    (next args).extra.second.deadline = (abstractNextExtra args).vdeadline := by
  have hvs := view_stable_field args h3
  have hAX : abstractNextExtra args =
    AbstractLogView.nextExtra ((interpretPrivateCall args.pcall0) args.codec)
    args.crypto args.codec (abstractStateOf args) (abstractTransitionOf args) :=
      rfl
  have hatr : (abstractTransitionOf args).base = args.tr.base := rfl
  cases hb : args.tr.base with
  | global g =>
    rw [(next_global args g hb).2.1, hAX]
    simp only [AbstractLogView.nextExtra]
    rw [hatr, hb]
    rfl
  | local_ dest ctx l =>
    rw [hb] at h3 hatr
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h3.2
    obtain ⟨c2, l2, ht2, hN2, hE2⟩ := next_vc_local args dest ctx l hb n hn
    rw [hAX] at hvs ⊢
    have hres := lv_nextExtra_vdeadline (interpretPrivateCall args.pcall0)
      args.crypto args.codec (abstractStateOf args) (abstractTransitionOf args)
        dest ctx l hatr
    rw [hres, ← hvs]
    have hdl : (next args).extra.second.deadline =
        AbstractViewChangeVote.nextDeadline args.st.stable
        (next args).extra.second.pstable
        args.st.time args.st.delay
        (ProtocolDefinitions.duration args.st.extra.second.params.duration0
          (AbstractProtocol2ViewChange.nodes2 args.st.nodes).length
            args.st.extra.second.params.view)
        args.st.extra.second.deadline
        (decide (AbstractViewChangeVote.MajoritySent
            (AbstractProtocol2ViewChange.nodes2 args.st.nodes)))
        (decide (AbstractViewChangeVote.MajoritySent
          (AbstractProtocol2ViewChange.nodes2 (next args).nodes)))
        (decide (AbstractViewChangeVote.AllDelivered
          (AbstractProtocol2ViewChange.nodes2 (next args).nodes)))
        (AbstractProtocol2ViewChange.transition2 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st
          (restrictedTransition args)).abs := by
      rw [hE2, hN2]
      rfl
    unfold AbstractLogView.nextViewDeadline
    rw [hatr]
    simp only [ifHonest_eq_ite_get!]
    rw [ite_pos' (abstractStateOf_honest args dest h3),
        abstract_nodes_next args hcx h2 dest ctx l hb h3]
    have hAD : AbstractLogView.AllNewViewDelivered
        (ProofBuilder.semiInterpretNodes interpretNode args.codec (next args)) ↔
        decide (AbstractViewChangeVote.AllDelivered
          (AbstractProtocol2ViewChange.nodes2 (next args).nodes)) = true := by
      rw [decide_eq_true_iff]
      have hl := ProofBuilder.semiInterpretNodes_spec interpretNode
          args.codec (next args)
      have hl2 := AbstractProtocol2ViewChange.nodes2_spec (next args).nodes
      rw [AbstractLogView.allNewViewDelivered_iff]
      rw [AbstractViewChangeVote.allDelivered_iff, hl, ← hl2]
      apply forall_congr'; intro i
      rw [semiInterpretNodes_getElem!, nodes2_getElem!]
      cases (next args).nodes[i]! <;> simp [interpretNodeHelper]
    have hMSi : ∀ st : State P1 P2, AbstractLogView.MajorityViewChangeSent
        (ProofBuilder.semiInterpretNodes interpretNode args.codec st) ↔
        decide (AbstractViewChangeVote.MajoritySent
          (AbstractProtocol2ViewChange.nodes2 st.nodes)) = true := by
      intro st
      rw [decide_eq_true_iff, ← majoritySent_aligns]
      simp only [AbstractLogView.MajorityViewChangeSent, MajorityViewChangeSent,
        nodesViewChangeSent_semi_interpret, seqHonest_semiInterpretNodes]
    have hMS := hMSi args.st
    have hMS' := hMSi (next args)
    have hVD : (abstractTransitionOf args).abs.vdeadline =
        (next args).extra.second.deadline := rfl
    have hsn : (abstractStateOf args).nodes =
        ProofBuilder.semiInterpretNodes interpretNode args.codec args.st := rfl
    rw [hsn]
    simp only [hAD, hMS, hMS', hVD, AbstractLogView.ValidAcquireDeadline]
    simp only [abstractStateOf, ProofBuilder.semiInterpretStateExtra,
        interpretExtra]
    obtain ⟨hdb, hdn⟩ := h1.2.2.2.2
    have hm := viewChange_sent_monotonic args (by rw [hb]; trivial)
        (by rw [hb]; exact h3)
    generalize hD : (next args).extra.second.deadline = D at hdl ⊢
    refine view_deadline_rules_agree _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ D hdl
    · intro h
      rw [decide_eq_true_iff, ← majorityViewChangeSent_nodes2] at h ⊢
      exact hm h
    · exact hdb
    · intro h
      rw [decide_eq_false_iff_not, ← majorityViewChangeSent_nodes2] at h
      simpa using hdn h

theorem el_nextBase_priv_mono {P M Nonce : Type}
    (pcall : Codec.Bytes M → AbstractEphemeralLog.PrivateCall P)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : AbstractEphemeralLog.State P)
    (tr : AbstractEphemeralLog.Transition P Nonce) :
    AbstractEphemeralLog.CheckPrepareCertificateMonotonic
      (pcall codec).certx st.extra.priv
      (AbstractEphemeralLog.nextBase (pcall codec) crypto codec
          st tr).priv := by
  rw [AbstractEphemeralLog.nextBase_old]
  split_ifs
  · intro c _; rfl
  · simp only [AbstractEphemeralLog.nextExtra]
    split_ifs with h
    · exact h
    · intro c _; rfl

theorem vc_nextBase_priv_mono {P M Nonce : Type}
    (pcall : Codec.Bytes M → AbstractViewChangeVote.PrivateCall P)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : AbstractViewChangeVote.State P)
    (tr : AbstractViewChangeVote.Transition P Nonce) :
    AbstractViewChangeVote.CheckCertificateMonotonic
      (pcall codec).vcertx st.extra.priv
      (AbstractViewChangeVote.nextBase (pcall codec) crypto codec
          st tr).priv := by
  simp only [AbstractViewChangeVote.nextBase,
      AbstractViewChangeVote.nextBaseHelper_old]
  split
  · intro c v _; rfl
  · split_ifs
    · simp only [AbstractViewChangeVote.nextExtra]
      split
      · rename_i h; exact h
      · intro c v _; rfl
    · intro c v _; rfl

theorem priv_field {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    interpretPrivate (next args) = (abstractNextExtra args).priv := by
  have hm1 : AbstractEphemeralLog.CheckPrepareCertificateMonotonic
      (args.pcall0.first (AbstractProtocol2ViewChange.codec1 args.codec)).certx
      args.st.extra.first.priv (next args).extra.first.priv := by
    rcases next_extra_cases args with h | h
    · rw [h]; intro c _; rfl
    · rw [h, extra_eb]
      exact el_nextBase_priv_mono args.pcall0.first args.crypto
        (AbstractProtocol2ViewChange.codec1 args.codec)
          (AbstractProtocol2ViewChange.state1 args.st) _
  have hm2 : AbstractViewChangeVote.CheckCertificateMonotonic
      (args.pcall0.second
          (AbstractProtocol2ViewChange.codec2 args.codec)).vcertx
      args.st.extra.second.priv (next args).extra.second.priv := by
    rcases next_extra_cases args with h | h
    · rw [h]; intro c v _; rfl
    · rw [h, extra_vc]
      exact vc_nextBase_priv_mono args.pcall0.second args.crypto
        (AbstractProtocol2ViewChange.codec2 args.codec)
          (AbstractProtocol2ViewChange.state2 args.st) _
  have hc : AbstractLogView.CheckPrepareCertificateMonotonic
      (interpretPrivateCall args.pcall0 args.codec).pcertx
        (abstractStateOf args).extra.priv
      (abstractTransitionOf args).abs.priv := hm1
  have hv : AbstractLogView.ViewCertificateMonotonic
      (interpretPrivateCall args.pcall0 args.codec).vcertx
        (abstractStateOf args).extra.priv
      (abstractTransitionOf args).abs.priv := hm2
  show _ = (AbstractLogView.nextExtra _ _ _ _ _).priv
  simp only [AbstractLogView.nextExtra]
  rw [ite_pos' ⟨hc, hv⟩]
  rfl

theorem evalues_field {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (hcx : ViewContextStep args)
    (h1 : QueryValidity args)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => True) :
    (next args).extra.first.evalues = (abstractNextExtra args).evalues := by
  have hatr : (abstractTransitionOf args).base = args.tr.base := rfl
  have hw : (abstractTransitionOf args).abs.evalues =
      (next args).extra.first.evalues := rfl
  show _ = (AbstractLogView.nextExtra _ _ _ _ _).evalues
  simp only [AbstractLogView.nextExtra]
  rw [hw]
  cases hb : args.tr.base with
  | global g =>
    rw [hatr, hb]
    obtain ⟨-, -, heb⟩ := next_global args g hb
    have ht1 := transition1_global args g hb
    rcases heb with h | h
    · rw [h]; rfl
    · rw [h]
      simp only [AbstractEphemeralLog.nextExtra]
      rw [ht1]
      rfl
  | local_ dest ctx l =>
    rw [hb] at h3
    obtain ⟨c1, l1, ht1, hu, hg⟩ :=
        interrupt_gates_agree args h1 dest ctx l hb h3
    have heb := next_eb_honest args dest ctx l hb h3
    simp only at heb
    rw [hatr, hb]
    simp only
    rw [heb]
    simp only [AbstractEphemeralLog.nextExtra]
    rw [ht1]
    simp only
    rw [hu]
    have hst : (abstractStateOf args).extra.evalues =
        (AbstractProtocol2ViewChange.state1 args.st).extra.evalues := rfl
    rw [hst]
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq,
        AbstractEphemeralLog.ValidContextValueAt,
        AbstractLogView.ValidContextValueAt]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inr h, h.2⟩
    · rintro (h | ⟨h | h, hv⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h

theorem extra_step_honest {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (hcx : ViewContextStep args)

    (h1 : InvarAt args.st)

    (h2 : QueryValidity args)

    (h3 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => True)

    (h4 : InterpretContextOkDeadline args.st) :

    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition LogViewAPI.Context Nonce
        (AbstractLogView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    interpretExtra args.codec (next args) =
      AbstractLogView.nextBase ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec ast atr := by
  intro ast atr
  have hNB :
      AbstractLogView.nextBase ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec ast atr = abstractNextExtra args := by
    simp only [AbstractLogView.nextBase_old]
    split_ifs with hc
    · exfalso
      have hatr : atr.base = args.tr.base := rfl
      revert hc h3
      rw [hatr]
      cases args.tr.base with
      | global g => simp
      | local_ dest ctx l =>
        intro h3 hc
        apply hc
        show dest < (abstractStateOf args).nodes.length ∧
          (abstractStateOf args).nodes[dest]!.isSome = true
        exact abstractStateOf_honest args dest h3
    · rfl
  rw [hNB]
  have hpv : ParamsViewsAgree args.st := h1.1
  have e_par := extra_params_step args
  have e_par' : (abstractNextExtra args).params =
      (abstractStateOf args).extra.params := rfl
  have e_priv := priv_field args
  have e_send := log_send_field args hpv h2 h3
  have e_sentry := log_sentry_field args h1 h2 h3
  have e_pcerts := vc_pcerts_field args h2 h3
  have e_ev := evalues_field args hcx h2 h3
  have e_comm := log_committing_field args h1 h2 h3 h4
  have e_cst := logCommit_stable_field args hpv h2 h3
  have e_vst := view_stable_field args h3
  have e_vdl := log_view_deadline_field args hcx h1 h2 h3
  have e_cdl := logCommit_deadline_field args h1 h2 h3
  generalize abstractNextExtra args = X at *
  cases X
  simp only [interpretExtra, AbstractLogView.ExtraState.mk.injEq] at *
  refine ⟨?_, e_priv, e_send, e_sentry, e_pcerts, e_ev, ?_, e_cst,
      e_vst, e_vdl, e_cdl⟩
  · rw [e_par', e_par.1, e_par.2]; rfl
  · exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact e_comm)

theorem extra_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (hcx : ViewContextStep args)

    (h1 : InvarAt args.st)

    (h2 : QueryValidity args)
    (h4 : InterpretContextOkDeadline args.st) :

    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition LogViewAPI.Context Nonce
        (AbstractLogView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    interpretExtra args.codec (next args) =
      AbstractLogView.nextBase ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec ast atr := by
  intro ast atr
  cases hb : args.tr.base with
  | global g => exact extra_step_honest args hcx h1 h2 (by rw [hb]; trivial) h4
  | local_ dest ctx l =>
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · exact extra_step_honest args hcx h1 h2 (by rw [hb]; exact hv) h4
    · obtain ⟨heb, hvc, hn⟩ :=
        byzantine_destination_stable args (by rw [hb]; trivial)
        (by rw [hb]; exact hv)
      have hst : next args = args.st := by
        have e := next_local args dest ctx l hb
        have hx : (next args).extra = args.st.extra := by
          cases hE : (next args).extra
          cases hS : args.st.extra
          rw [hE] at heb hvc; rw [hS] at heb hvc
          simp only at heb hvc; rw [heb, hvc]
        rw [e] at hx hn ⊢
        simp only at hx hn
        rw [hx, hn]
      have hatr : atr.base = .local_ dest ctx l := hb
      have hcond : ¬ (dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome) := by
        show ¬ (dest < (abstractStateOf args).nodes.length ∧
          (abstractStateOf args).nodes[dest]!.isSome)
        simpa only [abstractStateOf_nodes_length, abstractStateOf_node,
          Option.isSome_map] using hv
      rw [AbstractLogView.nextBase_old]
      simp only [hatr, hcond, not_false_eq_true, ↓reduceIte]
      rw [hst]; rfl

end LogViewRestriction
