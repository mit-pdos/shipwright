import Lib4.Frontend.Invar
import Framework.Link.AbstractProof

open Runtime (NodeID Time Event Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum Counter)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace FrontendRemoveNetwork

noncomputable def aState (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) : AbstractFrontend.State Private :=
  ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st

noncomputable def aTrans {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce) :
    AbstractFrontend.Transition Private Nonce :=
  { base := NetworkAbstraction.filterTransition st tr,
    abs := interpretTransition crypto addr codec cparams st tr }

theorem a_nodes_getElem!
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (i : Nat) :
    (aState codec cparams st).nodes[i]! =
      (st.nodes[i]!).map (interpretNodeHelper) := by
  simp only [aState, ProofBuilder.interpretStateExtra]
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_pos _ i hi]
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all [interpretNode]
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_neg _ i hi]
    rfl

theorem a_nodes_length
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) :
    (aState codec cparams st).nodes.length = st.nodes.length := by
  simp [aState, ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]

theorem a_nodeAt (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State)
    (id : Nat) : (aState codec cparams st).nodes.length = st.nodes.length ∧
    (id < st.nodes.length →
      (aState codec cparams st).nodes[id]!.isSome = st.nodes[id]!.isSome) ∧
    (id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      (aState codec cparams st).nodes[id]!.get! =
        interpretNodeHelper st.nodes[id]!.get!) := by
  refine ⟨a_nodes_length codec cparams st, fun _ => ?_, fun ⟨_, h⟩ => ?_⟩
  · rw [a_nodes_getElem!]; cases st.nodes[id]! <;> rfl
  · rw [a_nodes_getElem!]; cases hc : st.nodes[id]! <;> simp_all

theorem aTrans_base {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    (aTrans crypto addr codec cparams st (.local_ dest ctx l)).base =
      .local_ dest ctx l := by
  simp [aTrans, NetworkAbstraction.filterTransition]

theorem clockAt_eq
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (id : Nat) (h : HonestAt st.nodes id) :
    AbstractFrontend.clockAt (aState codec cparams st) id = stepTime st id := by
  have hc : (aState codec cparams st).extra.clocks = clocksOf st := rfl
  unfold AbstractFrontend.clockAt stepTime
  rw [hc]
  by_cases hm : id ∈ st.sched.donet
  · have hm' : id ∈ clocksOf st := by simp [clocksOf, hm, h]
    simp only [hm', ↓reduceDIte, ite_eq_left hm, Dafny.Map.get_eq_get!]
    simp [Dafny.Map.get!, clocksOf, Dafny.Map.get?_filter, h]
  · have hm' : id ∉ clocksOf st := by simp [clocksOf, hm]
    simp only [hm', ↓reduceDIte, ite_eq_right hm]

theorem interp_issue (node : FrontendImplementation.Node) (pay : Runtime.Message)
    (h : ∀ c : Nat, c ∈ node.issued ↔ c < node.nextCounter) :
    let node' : FrontendImplementation.Node :=
      { node with own := node.own.issue node.nextCounter pay,
                  nextCounter := node.nextCounter + 1 }
    interpretIssued node' = interpretIssued node ++ [pay] := by
  intro node'
  apply List.ext_getElem
  · simp [node', interpretIssued, interpretIssuedOf]
  · intro i h1 h2
    simp only [node', interpretIssued, interpretIssuedOf, Dafny.Seq.getElem_gen,
      List.getElem_append, FrontendImplementation.Node.issued,
      FrontendImplementation.OwnRequests.issue_issuedG]
    have h2' : i < node.nextCounter +
        1 := by simpa [interpretIssued, interpretIssuedOf] using h2
    split_ifs with hi
    · simp only [Dafny.Seq.length_gen] at hi
      simp only [issuedAt, Dafny.Map.mem_insert]
      have hne : i ≠ node.nextCounter := by omega
      have hmem : i ∈ node.issued := (h i).2 hi
      simp [hne, hmem, Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne]
    · simp only [Dafny.Seq.length_gen] at hi
      have hi' : i = node.nextCounter := by omega
      subst hi'
      simp [issuedAt, Dafny.Map.get!]

theorem issued_length (n : FrontendImplementation.Node) :
    (interpretIssued n).length = n.nextCounter := by
  simp [interpretIssued, interpretIssuedOf]

theorem submit_eq (n : FrontendImplementation.Node)
    (params : AbstractFrontend.Parameters) (e : Nat)
    (h : n.params.allotment = params.allotment) :
    submitFinal n e (budget1 n) =
      AbstractFrontend.submitted (interpretNodeHelper n) params e := by
  have hl : (interpretNodeHelper n).issued.length = n.nextCounter :=
      issued_length n
  have hs : (interpretNodeHelper n).submitted = n.submitted := rfl
  simp only [submitFinal, budget1, FrontendImplementation.submitBudget,
    AbstractFrontend.submitted, hl, hs, h]
  have key : ∀ N S A E : Nat,
      (if S < (if (if N < E + A then N else E + A) < S +
          (if N ≥ S then N - S else 0) then
          (if N < E + A then N else E + A) else
            S + (if N ≥ S then N - S else 0)) then
        (if (if N < E + A then N else E + A) < S +
            (if N ≥ S then N - S else 0) then
          (if N < E + A then N else E + A) else
            S + (if N ≥ S then N - S else 0)) else S) =
      (if S < (if N < E + A then N else E + A) then
          (if N < E + A then N else E + A) else S) := by
    intro N S A E
    split_ifs <;> omega
  exact key _ _ _ _

theorem interp_prune (n : FrontendImplementation.Node) (e : Nat) :
    interpretNodeHelper (FrontendImplementation.prune n e) =
      { interpretNodeHelper n with
        low := FrontendAPI.pruneBound n.low n.submitted e } := by
  have h := FrontendImplementation.prune_low n e
  simp only [interpretNodeHelper]
  rw [h]
  rfl

theorem other_finish (n1 : FrontendImplementation.Node)
    (params : AbstractFrontend.Parameters) (e : Nat) (c cA T : Time)
    (lowA : Counter)
    (hall : n1.params.allotment = params.allotment)
    (hc : n1.time ≤ c) (hcT : c ≤ T) (hcA : cA = c) (hlow : n1.low = lowA) :
    interpretNodeHelper
      (if submitFinal n1 e (budget1 n1) > n1.submitted then
        FrontendImplementation.prune
          { n1 with submitted := submitFinal n1 e (budget1 n1),
                    time := (if c > n1.time then c else n1.time),
                    sent := if e == n1.submitted then
                      (if c > n1.time then c else n1.time) else n1.sent } e
      else FrontendImplementation.prune
        { n1 with submitted := submitFinal n1 e (budget1 n1) } e) =
    (let A1 := interpretNodeHelper n1
     let S := AbstractFrontend.submitted A1 params e
     let A2 := if S > A1.submitted then
         let t0 := if cA > A1.time then cA else A1.time
         let t := if t0 > T then T else t0
         { A1 with submitted := S, time := t,
                   sent := (if e = A1.submitted then t else A1.sent) }
       else A1
     { A2 with low := AbstractFrontend.lowAfter lowA A2 e }) := by
  have hS := submit_eq n1 params e hall
  generalize submitFinal n1 e (budget1 n1) = fin at *
  subst hS hlow
  dsimp only
  rw [hcA]
  have hA1s : (interpretNodeHelper n1).submitted = n1.submitted := rfl
  have hA1t : (interpretNodeHelper n1).time = n1.time := rfl
  rw [hA1s, hA1t]
  by_cases hf : AbstractFrontend.submitted (interpretNodeHelper n1) params e >
      n1.submitted
  · rw [ite_eq_left hf, ite_eq_left hf, interp_prune]
    simp only [beq_iff_eq]
    have ht : (if (if c > n1.time then c else n1.time) > T then T else
        (if c > n1.time then c else n1.time)) =
        (if c > n1.time then c else n1.time) := by
      have hle : (if c > n1.time then c else n1.time) ≤ T := by
        split
        · exact hcT
        · exact Nat.le_trans hc hcT
      exact ite_eq_right (Nat.not_lt.2 hle)
    rw [ht]
    rfl
  · rw [ite_eq_right hf, ite_eq_right hf, interp_prune]
    have hfe : AbstractFrontend.submitted (interpretNodeHelper n1) params e =
        n1.submitted := by
      have hge := submitFinal_ge n1 e (budget1 n1)
      rw [submit_eq n1 params e hall] at hge
      exact Nat.le_antisymm (Nat.le_of_not_lt hf) hge
    simp only [AbstractFrontend.lowAfter, hfe]
    rfl

theorem node_next_timeout {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (h1 : Invar crypto addr codec cparams st)
    (h2 : (match tr with | .local_ _ _ (.timeout _) => True | _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) (e : Nat) :
    let ast := aState codec cparams st
    let atr := aTrans crypto addr codec cparams st tr
    match tr with
    | .local_ dest _ _ =>
      interpretNodeHelper (FrontendImplementation.ownStep codec st.nodes[dest]!.get!
          (stepInput crypto st tr) e).1 =
        AbstractFrontend.nextNodeLocal crypto ast atr
          (interpretNodeHelper st.nodes[dest]!.get!) e
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h2.1.elim
  cases l with
  | timeout t =>
    obtain ⟨-, hd, hs, hle⟩ := h2
    simp only
    have hinv := h1.1 dest ⟨hd, hs⟩
    have hb := aTrans_base (addr := addr) crypto codec cparams st dest ctx (.timeout t)
    have hT := handle_timeout codec st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx (.timeout t)))
      (stepInput_netSys crypto st _) rfl t rfl e
    rw [hT]
    simp only [AbstractFrontend.nextNodeLocal, hb]
    by_cases hI : FrontendImplementation.idle st.nodes[dest]!.get! = true
    · have h0 : st.nodes[dest]!.get!.submitted = 0 := by
        simpa [FrontendImplementation.idle] using hI
      have hc : ¬ AbstractFrontend.Clocked
          (interpretNodeHelper st.nodes[dest]!.get!) := by
        intro hc
        exact absurd h0 (Nat.pos_iff_ne_zero.1 hc)
      rw [ite_eq_left hI, ite_eq_left (Or.inl hc)]
    · have hc : ¬ (¬ AbstractFrontend.Clocked
          (interpretNodeHelper st.nodes[dest]!.get!) ∨
          t > (aState codec cparams st).time) := by
        rintro (hc | hc)
        · apply hc
          show st.nodes[dest]!.get!.submitted > 0
          simp only [FrontendImplementation.idle, beq_iff_eq] at hI
          exact Nat.pos_of_ne_zero hI
        · exact absurd hle (Nat.not_le.mpr hc)
      rw [ite_eq_right hI, ite_eq_right hc]
      have hdur : (aState codec cparams st).extra.params.duration =
          st.nodes[dest]!.get!.params.duration := hinv.2.2.1.symm
      rw [hdur]
      rfl
  | _ => exact h2.1.elim

theorem node_next_other {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (h1 : Invar crypto addr codec cparams st)
    (h2 : (match tr with
      | .local_ _ _ (.timeout _) => False
      | .local_ _ _ _ => True
      | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) (e : Nat) :
    let ast := aState codec cparams st
    let atr := aTrans crypto addr codec cparams st tr
    match tr with
    | .local_ dest _ _ =>
      interpretNodeHelper (FrontendImplementation.ownStep codec st.nodes[dest]!.get!
          (stepInput crypto st tr) e).1 =
        AbstractFrontend.nextNodeLocal crypto ast atr
          (interpretNodeHelper st.nodes[dest]!.get!) e
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨hl, hd, hs, -⟩ := h2
  simp only
  have hinv := h1.1 dest ⟨hd, hs⟩
  obtain ⟨-, -, -, hall, hdom, hsubn, -, htime, -⟩ := hinv
  have hb := aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hev : ∀ t, (stepInput crypto st (.local_ dest ctx l)).evt ≠
      .timeout t := by
    intro t ht
    cases l with
    | timeout t' => exact hl.elim
    | _ => cases ht
  have hH := handle_other codec st.nodes[dest]!.get!
    (stepInput crypto st (.local_ dest ctx l)) (stepInput_netSys crypto st _)
    rfl hev e
  rw [hH]
  have hctx : (stepInput crypto st (.local_ dest ctx l)).ctx = ctx := rfl
  have hclk : (stepInput crypto st (.local_ dest ctx l)).sys.clock () =
      stepTime st dest := rfl
  rw [hctx, hclk]
  have hcA := clockAt_eq codec cparams st dest ⟨hd, hs⟩
  have hTle : stepTime st dest ≤ (aState codec cparams st).time := by
    show stepTime st dest ≤ st.sched.time
    unfold stepTime
    split
    · exact h1.2.1.1 dest ‹_›
    · exact Nat.zero_le _
  have hpar : (aState codec cparams st).extra.params.allotment =
      st.nodes[dest]!.get!.params.allotment := hall.symm
  obtain ⟨f1, f2, -, f4, f5, -, -, f8⟩ := issueStep_fields st.nodes[dest]!.get!
    ctx (stepInput crypto st (.local_ dest ctx l)).evt
  have hA1 : (match l with
      | .interrupt => AbstractFrontend.issue
          (interpretNodeHelper st.nodes[dest]!.get!)
          (aTrans crypto addr codec cparams st (.local_ dest ctx l))
      | _ => interpretNodeHelper st.nodes[dest]!.get!) =
      interpretNodeHelper (issued1 st.nodes[dest]!.get! ctx
        (stepInput crypto st (.local_ dest ctx l)).evt) := by
    cases l with
    | timeout t' => exact hl.elim
    | message c s m p => rfl
    | interrupt =>
      simp only [AbstractFrontend.issue, hb]
      show _ = interpretNodeHelper (FrontendImplementation.issueStep
        st.nodes[dest]!.get! ctx .interrupt)
      unfold FrontendImplementation.issueStep
      rcases hi : ctx.interrupt () with pay | -
      · simp only
        have hi2 := interp_issue _ pay hdom
        simp only at hi2
        simp only [interpretNodeHelper, hi2]
        rfl
      · rfl
  have hfin := other_finish (issued1 st.nodes[dest]!.get! ctx
      (stepInput crypto st (.local_ dest ctx l)).evt)
    (aState codec cparams st).extra.params e (stepTime st dest)
    (AbstractFrontend.clockAt (aState codec cparams st) dest)
    (aState codec cparams st).time st.nodes[dest]!.get!.low
    (by rw [f1, hpar]) (by rw [f2]; exact htime) hTle hcA f5
  rw [hfin]
  simp only [AbstractFrontend.nextNodeLocal, hb]
  rw [← hA1]
  cases l with
  | timeout t' => exact hl.elim
  | _ => rfl

theorem readingOf_eq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (evt : Event) :
    AbstractFrontend.readingOf (privateCall crypto codec)
        (aState codec cparams st).extra.priv evt =
      FrontendImplementation.readReplyEvt codec st.nodes.length
        (verifier crypto (Private.mk st.nodes st.sched.signed)) evt := by
  cases evt <;> rfl

theorem runs_iff {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce)) :
    AbstractFrontend.Runs (aState codec cparams st)
      (aTrans crypto addr codec cparams st (.local_ dest ctx l))
      (interpretNodeHelper st.nodes[dest]!.get!) ↔
      FrontendImplementation.skipsReplies st.nodes[dest]!.get!
        (stepInput crypto st (.local_ dest ctx l)) = false := by
  have hb := aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  unfold AbstractFrontend.Runs FrontendImplementation.skipsReplies
  rw [hb]
  cases l with
  | timeout t => simp [stepInput, EnumeratedNetwork.transitionEvent]
  | interrupt => simp [stepInput, EnumeratedNetwork.transitionEvent]
  | message c s m p => simp [stepInput, EnumeratedNetwork.transitionEvent]

theorem rereply_eq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (dest : NodeID)
    (kept : FrontendAPI.Kept) (evt : Event) :
    FrontendImplementation.rereply codec st.nodes.length
        (verifier crypto (Private.mk st.nodes st.sched.signed)) kept evt =
      AbstractFrontend.rereplyOf (privateCall crypto codec)
        (Private.mk st.nodes st.sched.signed) dest kept evt := by
  cases evt with
  | message msg sigs =>
    simp only [FrontendImplementation.rereply, AbstractFrontend.rereplyOf,
      privateCall, validateRequest]
    rcases sigs with _ | ⟨sig, _ | ⟨s2, rest⟩⟩
    · rfl
    · cases hm : codec.dec msg with
      | none => rfl
      | some m =>
        cases m with
        | request src raw =>
          simp only []
          cases hr : codec.dec raw with
          | none => rfl
          | some r =>
            cases r with
            | rawRequest cnt pay =>
              simp only []
              by_cases hs : src < st.nodes.length
              · simp only [hs, ↓reduceIte, ge_iff_le, Nat.not_le.mpr hs]
                cases hk : (kept.getD src Dafny.Map.empty).get? cnt with
                | none =>
                  by_cases hv : verifier crypto (Private.mk st.nodes
                    st.sched.signed) src raw sig () = true <;> simp [hv, hk]
                | some r =>
                  by_cases hv : verifier crypto (Private.mk st.nodes
                    st.sched.signed) src raw sig () = true <;> simp [hv, hk]
              · simp [hs, Nat.le_of_not_lt hs]
            | _ => rfl
        | _ => rfl
    · rfl
  | _ => rfl

theorem node_next_reply {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : Invar crypto addr codec cparams st)
    (hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce))
    (n1 : FrontendImplementation.Node) :
    interpretNodeHelper (FrontendImplementation.replyNode codec st.nodes[dest]!.get!
        n1 (stepInput crypto st (.local_ dest ctx l))) =
      AbstractFrontend.replyAfter (privateCall crypto codec) crypto
        (aState codec cparams st) (aTrans crypto addr codec cparams st (.local_ dest ctx l))
        (interpretNodeHelper st.nodes[dest]!.get!)
        (interpretNodeHelper n1) := by
  have hinv := h1.1 dest ⟨hok.1, hok.2.1⟩
  have hrep : st.nodes[dest]!.get!.params.replicas =
      (interpretParams st.nodes).replicas := hinv.2.2.2.2.2.2.2.2.2
  obtain ⟨hsz, hid, -, hall, -⟩ := hinv
  have hb := aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hruns := runs_iff (addr := addr) crypto codec cparams st dest ctx l hok
  unfold FrontendImplementation.replyNode FrontendImplementation.replyNodeCol
    FrontendImplementation.collectEvt AbstractFrontend.replyAfter
  rw [hb]
  by_cases hs : FrontendImplementation.skipsReplies st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx l)) = true
  · have hr : ¬ AbstractFrontend.Runs (aState codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l))
        (interpretNodeHelper st.nodes[dest]!.get!) := by
      intro h
      have := hruns.1 h
      rw [hs] at this
      cases this
    simp only [hs, ↓reduceIte, hr]
  · have hr := hruns.2 (by simpa using hs)
    simp only [hs, Bool.false_eq_true, ↓reduceIte, hr]
    have hrd := readingOf_eq crypto codec cparams st
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l :
        FrontendNetwork.Transition Nonce))
    rw [hrd]
    have hpa : (aState codec cparams st).extra.params.allotment =
        st.nodes[dest]!.get!.params.allotment := hall.symm
    have hlen : (aState codec cparams st).nodes.length = st.nodes.length :=
      a_nodes_length codec cparams st
    have hpr : (aState codec cparams st).extra.params.replicas =
        st.nodes[dest]!.get!.params.replicas := hrep.symm
    rw [hpa, hpr]
    simp only [hsz, hid]
    rfl

theorem notified_eq {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : Invar crypto addr codec cparams st)
    (hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce)) :
    FrontendImplementation.notifiedOf st.nodes[dest]!.get!
        (stepInput crypto st (.local_ dest ctx l))
        (FrontendImplementation.collectEvt codec st.nodes[dest]!.get!
          (stepInput crypto st (.local_ dest ctx l))) =
      AbstractFrontend.notifiedAfter (privateCall crypto codec) crypto
        (aState codec cparams st) (aTrans crypto addr codec cparams st (.local_ dest ctx l))
        (interpretNodeHelper st.nodes[dest]!.get!) := by
  unfold AbstractFrontend.notifiedAfter
  rw [← node_next_reply crypto (addr := addr) codec cparams st dest ctx l h1 hok]
  unfold FrontendImplementation.replyNode FrontendImplementation.replyNodeCol
    FrontendImplementation.notifiedOf
  split <;> rfl

theorem tr_set_get_self {α : Type} (l : List (Option α))
    (i : Nat) (a : α) (h : i < l.length) : (l.set i (some a))[i]! = some a := by
  rw [getElem!_pos _ i (by simpa using h)]
  simp

theorem node_next_local {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (h1 : Invar crypto addr codec cparams st)
    (h2 : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    let st' := nextSt crypto addr codec st tr
    let ast := aState codec cparams st
    let atr := aTrans crypto addr codec cparams st tr
    match tr with
    | .local_ dest _ _ =>
      dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      interpretNodeHelper st'.nodes[dest]!.get! =
        AbstractFrontend.replyAfter (privateCall crypto codec) crypto ast atr
          (interpretNodeHelper st.nodes[dest]!.get!)
          (AbstractFrontend.nextNodeLocal crypto ast atr
            (interpretNodeHelper st.nodes[dest]!.get!)
            (AbstractFrontend.notifiedAfter (privateCall crypto codec) crypto ast
              atr (interpretNodeHelper st.nodes[dest]!.get!)))
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h2.elim
  obtain ⟨hd, hs⟩ := h2
  have hsh := nextState_shape crypto (addr := addr) codec st (.local_ dest ctx l) h1.2.2.2.1
  simp only at hsh ⊢
  by_cases hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
      FrontendNetwork.Transition Nonce)
  · rw [ite_eq_left hok] at hsh
    rw [hsh.1, tr_set_get_self _ _ _ hd]
    refine ⟨by simpa using hd, rfl, ?_⟩
    simp only [Option.get!_some]
    rw [stepHandle_eq, node_next_reply crypto (addr := addr) codec cparams st dest ctx l h1 hok,
      ← notified_eq crypto (addr := addr) codec cparams st dest ctx l h1 hok]
    congr 1
    cases l with
    | timeout t =>
      exact node_next_timeout crypto (addr := addr) codec cparams st
          (.local_ dest ctx (.timeout t)) h1 ⟨trivial, hok⟩ _
    | interrupt =>
      exact node_next_other crypto (addr := addr) codec cparams st
          (.local_ dest ctx .interrupt) h1 ⟨trivial, hok⟩ _
    | message c s m p =>
      exact node_next_other crypto (addr := addr) codec cparams st
        (.local_ dest ctx (.message c s m p)) h1 ⟨trivial, hok⟩ _
  · rw [ite_eq_right hok] at hsh
    rw [hsh.1]
    refine ⟨hd, hs, ?_⟩
    have hb := aTrans_base (addr := addr) crypto codec cparams st dest ctx l
    cases l with
    | timeout t =>
      have ht : t > (aState codec cparams st).time := by
        simp only [aState, ProofBuilder.interpretStateExtra]
        exact Nat.lt_of_not_le (fun h => hok ⟨hd, hs, h⟩)
      simp only [AbstractFrontend.replyAfter, AbstractFrontend.Runs,
        AbstractFrontend.nextNodeLocal, hb]
      rw [ite_eq_left (Or.inr ht), ite_eq_right (fun h => h.elim)]
    | interrupt => exact (hok ⟨hd, hs, trivial⟩).elim
    | message c s m p => exact (hok ⟨hd, hs, trivial⟩).elim

noncomputable def aNext {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message) :
    AbstractFrontend.State Private →
      AbstractFrontend.Transition Private Nonce →
      AbstractFrontend.State Private :=
  ProofBuilder.next AbstractFrontend.TickOk
    (AbstractFrontend.nextBase (privateCall crypto codec) crypto)
    (AbstractFrontend.nextNode (privateCall crypto codec) crypto)

theorem tr_nextNodes_get
    {ExtraState ExtraTransition Node Context Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (st : ProofBuilder.AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) (i : Nat) :
    (ProofBuilder.nextNodes nextNode st tr)[i]! =
      (st.nodes[i]!).map (nextNode st tr i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_pos _ i hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_neg _ i hi]
    rfl

theorem tr_aNext_nodes {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (ast : AbstractFrontend.State Private)
    (atr : AbstractFrontend.Transition Private Nonce) :
    (aNext crypto codec ast atr).nodes =
      match atr.base with
      | .global _ => ast.nodes
      | .local_ _ _ _ => ProofBuilder.nextNodes
          (AbstractFrontend.nextNode (privateCall crypto codec) crypto)
          ast atr := by
  simp only [aNext, ProofBuilder.next]
  rcases hb : atr.base with g | ⟨d, c, l⟩
  · split_ifs
    · rfl
    · cases g <;> rfl
  · rw [ite_eq_right (by simp)]

theorem nodes_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (h : Invar crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    (aState codec cparams st').nodes =
      (aNext crypto codec (aState codec cparams st)
          (aTrans crypto addr codec cparams st tr)).nodes := by
  intro st'
  have hsh := nextState_shape crypto (addr := addr) codec st tr h.2.2.2.1
  have hlen' : st'.nodes.length = st.nodes.length := by
    show (nextSt crypto addr codec st tr).nodes.length = st.nodes.length
    rcases step_cases crypto (addr := addr) codec st tr h.2.2.2.1 with ⟨hn, -⟩ | hl
    · rw [hn]
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hl.elim
      · rw [hl.2.1, List.length_set]
  rw [tr_aNext_nodes]
  rcases tr with g | ⟨dest, ctx, l⟩
  · have hn : st'.nodes = st.nodes := by
      simp only at hsh; split at hsh <;> exact hsh.1
    have hb : (aTrans crypto addr codec cparams st (.global g)).base = .global
        (NetworkAbstraction.filterTransition st (EnumeratedNetwork.Transition.global g :
          FrontendNetwork.Transition Nonce) |> fun t => match t with
            | .global g' => g' | .local_ _ _ _ => g) := by
      simp only [aTrans, NetworkAbstraction.filterTransition]
      split <;> rfl
    rw [hb]
    apply List.ext_getElem!_option _ _
        (by rw [a_nodes_length, a_nodes_length, hlen'])
    intro i _
    rw [a_nodes_getElem!, a_nodes_getElem!, hn]
  · rw [aTrans_base]
    apply List.ext_getElem!_option _ _ (by rw [a_nodes_length,
                                            ProofBuilder.nextNodes_spec,
      a_nodes_length, hlen'])
    intro i _
    rw [a_nodes_getElem!, tr_nextNodes_get, a_nodes_getElem!]
    unfold AbstractFrontend.nextNode
    simp only [aTrans_base]
    by_cases hi : i = dest
    · subst hi
      by_cases hs : i < st.nodes.length ∧ st.nodes[i]!.isSome = true
      · have hl :=
            node_next_local crypto (addr := addr) codec cparams st (.local_ i ctx l) h hs
        simp only at hl
        obtain ⟨-, hl1, hl2⟩ := hl
        cases hc : st'.nodes[i]! with
        | none => simp [st', hc] at hl1
        | some n' =>
          cases hc0 : st.nodes[i]! with
          | none => simp [hc0] at hs
          | some n0 =>
            simp only [st', hc, hc0, Option.get!_some] at hl2
            simp only [Option.map_some, ↓reduceIte]
            rw [hl2]
      · have hn : st'.nodes[i]! = st.nodes[i]! := by
          simp only at hsh
          split at hsh
          · rename_i hok; exact (hs ⟨hok.1, hok.2.1⟩).elim
          · rw [hsh.1]
        rw [hn]
        cases hc0 : st.nodes[i]! with
        | none => rfl
        | some n0 =>
          exfalso; apply hs
          refine ⟨?_, by simp [hc0]⟩
          by_contra hlt
          rw [getElem!_neg _ i hlt] at hc0
          cases hc0
    · have hn : st'.nodes[i]! = st.nodes[i]! := by
        simp only at hsh
        split at hsh
        · rw [hsh.1]
          by_cases hlt : i < st.nodes.length
          · rw [getElem!_pos _ i (by simpa using hlt), getElem!_pos _ i hlt]
            simp [Ne.symm hi]
          · rw [getElem!_neg _ i (by simpa using hlt), getElem!_neg _ i hlt]
        · rw [hsh.1]
      rw [hn]
      cases st.nodes[i]! <;> simp [hi]

end FrontendRemoveNetwork
