import Lib4.CoreReq.Transition

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

def aw (x : AbstractCoreReq.Node) : AbstractCoreReq.Node :=
  { x with awake := true }

theorem adopt_aw (x : AbstractCoreReq.Node) (c : Option (Nat × ViewProof))
    (now : Time) :
    AbstractCoreReq.adopt (aw x) c now = aw (AbstractCoreReq.adopt x c now) := by
  unfold AbstractCoreReq.adopt
  rcases c with _ | c
  · rfl
  · dsimp only
    by_cases h : c.1 > x.epoch
    · have h' : c.1 > (aw x).epoch := h
      rw [ite_eq_left h, ite_eq_left h']
      rfl
    · have h' : ¬ c.1 > (aw x).epoch := h
      rw [ite_eq_right h, ite_eq_right h']

theorem releaseKey_aw (x : AbstractCoreReq.Node) (k : Key) :
    AbstractCoreReq.releaseKey (aw x) k =
      aw (AbstractCoreReq.releaseKey x k) := by
  unfold AbstractCoreReq.releaseKey
  by_cases h : k ∈ x.held
  · have h' : k ∈ (aw x).held := h
    rw [ite_eq_left h, ite_eq_left h']
    rfl
  · have h' : k ∉ (aw x).held := h
    rw [ite_eq_right h, ite_eq_right h']

theorem release_aw (x : AbstractCoreReq.Node) (keys : List Key) :
    AbstractCoreReq.release (aw x) keys = aw (AbstractCoreReq.release x keys) := by
  induction hn :
      keys.length using Nat.strong_induction_on generalizing keys x with
  | _ n ih =>
    rw [AbstractCoreReq.release, AbstractCoreReq.release]
    by_cases h : keys.length = 0
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      rw [releaseKey_aw, ih _ (by simp; omega) _ _ rfl]

theorem admit_aw (params : AbstractCoreReq.Parameters)
    (x : AbstractCoreReq.Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wf : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) (now : Time) :
    AbstractCoreReq.admit_ params (aw x) size expected wf oc now =
      aw (AbstractCoreReq.admit_ params x size expected wf oc now) := by
  have hok : AbstractCoreReq.AdmitOk params (aw x) size expected wf oc =
      AbstractCoreReq.AdmitOk params x size expected wf oc := rfl
  unfold AbstractCoreReq.admit_
  rw [hok]
  by_cases h : AbstractCoreReq.AdmitOk params x size expected wf oc
  · rw [ite_eq_left h, ite_eq_left h]
    rcases oc with _ | c
    · rfl
    · rfl
  · rw [ite_eq_right h, ite_eq_right h]

theorem learn_aw {Nonce : Type} (pcall : AbstractCoreReq.PrivateCall)
    (x : AbstractCoreReq.Node) (tr : AbstractCoreReq.Transition Nonce)
    (evt : Event) (now : Time) :
    AbstractCoreReq.learn pcall (aw x) tr evt now =
      aw (AbstractCoreReq.learn pcall x tr evt now) := by
  have hok : AbstractCoreReq.LearnOk pcall (aw x) tr evt =
      AbstractCoreReq.LearnOk pcall x tr evt := rfl
  unfold AbstractCoreReq.learn
  rw [hok]
  by_cases h : AbstractCoreReq.LearnOk pcall x tr evt
  · rw [ite_eq_left h, ite_eq_left h]
    rcases evt with _ | _ | ⟨m, s⟩
    · rfl
    · rfl
    · exact adopt_aw _ _ _
  · rw [ite_eq_right h, ite_eq_right h]

theorem mark_aw (x : AbstractCoreReq.Node)
    (marks : List (SeqNum × Option Key)) :
    AbstractCoreReq.mark (aw x) marks = aw (AbstractCoreReq.mark x marks) := by
  induction marks generalizing x with
  | nil =>
    rw [AbstractCoreReq.mark, AbstractCoreReq.mark]
    simp
  | cons a t ih =>
    rcases a with ⟨slot, okey⟩
    rw [AbstractCoreReq.mark, AbstractCoreReq.mark]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    rcases okey with _ | k
    · dsimp only
      rw [← ih]
      rfl
    · dsimp only
      by_cases hk : k ∈ x.held
      · have hk' : k ∈ (aw x).held := hk
        rw [ite_eq_left hk, ite_eq_left hk', ← ih]
        rfl
      · have hk' : k ∉ (aw x).held := hk
        rw [ite_eq_right hk, ite_eq_right hk', ← ih]
        rfl

theorem track_aw (x : AbstractCoreReq.Node) (e : Option (SeqNum × Nat))
    (v : Option Nat) :
    AbstractCoreReq.track (aw x) e v = aw (AbstractCoreReq.track x e v) := by
  unfold AbstractCoreReq.track
  rcases e with _ | e <;> rcases v with _ | v
  · rfl
  · dsimp only
    by_cases h : v > x.top
    · have h' : v > (aw x).top := h
      (rw [ite_eq_left h, ite_eq_left h']); rfl
    · have h' : ¬ v > (aw x).top := h
      rw [ite_eq_right h, ite_eq_right h']
  · rfl
  · dsimp only
    by_cases h : v > (if e.2 > x.top then e.2 else x.top)
    · have h' : v > (if e.2 > (aw x).top then e.2 else (aw x).top) := h
      (rw [ite_eq_left h, ite_eq_left h']); rfl
    · have h' : ¬ v > (if e.2 > (aw x).top then e.2 else (aw x).top) := h
      (rw [ite_eq_right h, ite_eq_right h']); rfl

theorem raise_aw (x : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    AbstractCoreReq.raise (aw x) c = aw (AbstractCoreReq.raise x c) := by
  unfold AbstractCoreReq.raise
  rcases c with _ | ⟨k, cert⟩
  · rfl
  · dsimp only
    by_cases h : k > x.wm
    · have h' : k > (aw x).wm := h
      (rw [ite_eq_left h, ite_eq_left h']); rfl
    · have h' : ¬ k > (aw x).wm := h
      rw [ite_eq_right h, ite_eq_right h']

theorem install_aw (x : AbstractCoreReq.Node)
    (inst : Option (SeqNum × CoreAPI.ExpectedQ)) :
    AbstractCoreReq.install (aw x) inst = aw (AbstractCoreReq.install x inst) := by
  rcases inst with _ | ⟨num, exp⟩
  · rfl
  · unfold AbstractCoreReq.install
    dsimp only
    rw [← release_aw]
    rfl

theorem tr_ticks_iff (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (ctx : CoreReqAPI.Context) :
    Idle node ctx ↔ ¬ AbstractCoreReq.Ticks (interpretNodeHelper codec node) ctx := by
  have hi := initLike_iff codec node
  simp only [Idle, CoreReqImplementation.idle, AbstractCoreReq.Ticks]
  have e1 : (interpretNodeHelper codec node).awake = node.awake := rfl
  have e2 : (interpretNodeHelper codec node).held.size > 0 ↔
      ¬ node.held.size = 0 := by
    show node.held.toMap.size > 0 ↔ _
    rw [gt_iff_lt, Nat.pos_iff_ne_zero, ne_eq, ← KeyMap.size_eq_zero_iff_toMap]
  rw [e1, e2]
  revert hi
  generalize CoreReqImplementation.initLike node = b
  generalize AbstractCoreReq.Initial (interpretNodeHelper codec node) = P
  intro hb
  cases node.awake <;>
    by_cases h2 : node.held.size = 0 <;>
    cases hq : ctx.peerQuiet () <;> cases hp : ctx.peerInitial () <;>
    cases h3 : ctx.behind <;> cases b <;> simp_all

theorem node_next_timeout {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (h1 : Invar crypto addr codec cparams st)
    (h2 : (match tr with | .local_ _ _ (.timeout _) => True | _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    let ast := aState codec cparams st
    let atr := aTrans crypto addr codec cparams st tr
    match tr with
    | .local_ dest _ _ =>
      interpretNodeHelper codec (stepHandle crypto codec st tr).1 =
        AbstractCoreReq.nextNodeLocal (privateCall crypto codec)
          crypto codec ast atr (interpretNodeHelper codec st.nodes[dest]!.get!)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h2.1.elim
  cases l with
  | timeout ltime =>
    obtain ⟨-, hd, hs, hle⟩ := h2
    simp only
    have hinv := mc_nodeInvarAt h1 dest hd hs
    have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx (.timeout ltime)
    have hnet :=
      (procedures_netSys crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed (stepTime st dest) (fun _ _ _ => { force := fun _ => true })).1
    have hT := handle_timeout_below codec st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx (.timeout ltime))) trivial hnet
      (size_honest hinv.size)
    simp only [stepInput, EnumeratedNetwork.transitionEvent] at hT
    simp only [stepHandle, stepInput, EnumeratedNetwork.transitionEvent]
    simp only [AbstractCoreReq.nextNodeLocal, hb]
    have hidle := tr_ticks_iff codec st.nodes[dest]!.get! ctx
    by_cases hI : Idle st.nodes[dest]!.get! ctx
    · simp only [hI, ↓reduceIte] at hT
      rw [hT, ite_eq_left (Or.inl (hidle.1 hI))]
    · simp only [hI, ↓reduceIte] at hT
      have hc : ¬ (¬ AbstractCoreReq.Ticks
          (interpretNodeHelper codec st.nodes[dest]!.get!) ctx ∨
          ltime > (aState codec cparams st).time) := by
        rintro (hc | hc)
        · exact hI (hidle.2 hc)
        · simp only [aState, ProofBuilder.interpretStateExtra] at hc
          exact absurd hle (Nat.not_le.mpr hc)
      rw [hT, ite_eq_right hc]
      have hsus := interp_suspect codec st.nodes[dest]!.get!
        (aState codec cparams st).extra.params
        (aState codec cparams st).nodes.length ctx.expected
        (if ltime > st.nodes[dest]!.get!.time then
            ltime else st.nodes[dest]!.get!.time)
        ⟨hinv.vduration, by rw [mc_a_nodes_length]; exact hinv.size⟩
      have hdur : (aState codec cparams st).extra.params.duration =
          st.nodes[dest]!.get!.params.duration := hinv.duration.symm
      have hTS : ∀ (n : CoreReqImplementation.Node) (a b : Nat),
          interpretNodeHelper codec { n with time := a, sent := b } =
            { interpretNodeHelper codec n with time := a, sent := b } :=
              fun _ _ _ => rfl
      rw [hTS, hsus, hdur]
      have et : (interpretNodeHelper codec st.nodes[dest]!.get!).time =
          st.nodes[dest]!.get!.time := rfl
      have es : (interpretNodeHelper codec st.nodes[dest]!.get!).sent =
          st.nodes[dest]!.get!.sent := rfl
      simp only [et, es, decide_eq_true_eq]
  | _ => exact h2.1.elim

noncomputable def trA2 (node : AbstractCoreReq.Node)
    (ctx : CoreReqAPI.Context) (now : Time) : AbstractCoreReq.Node :=
  let node0 := AbstractCoreReq.adopt node (ctx.newCertificate) now
  let node1 := AbstractCoreReq.release node0 (ctx.executed)
  match ctx.decided with
  | some dv => AbstractCoreReq.unflight node1 dv.1 dv.2
  | none => node1

noncomputable def trA3 {Nonce : Type}
    (pcall : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractCoreReq.State)
    (tr : AbstractCoreReq.Transition Nonce)
    (ctx : CoreReqAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (node2 : AbstractCoreReq.Node) (now : Time) : AbstractCoreReq.Node :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let node2a := AbstractCoreReq.admit_ st.extra.params node2
      st.extra.params.issuers ctx.expected ctx.wellformed
      (AbstractCoreReq.offered pcall ctx evt) now
  match l with
  | .interrupt => node2a
  | _ => AbstractCoreReq.learn pcall node2a tr evt now

theorem trA2_aw (x : AbstractCoreReq.Node) (ctx : CoreReqAPI.Context)
    (now : Time) : trA2 (aw x) ctx now = aw (trA2 x ctx now) := by
  unfold trA2
  dsimp only
  rw [adopt_aw, release_aw]
  cases ctx.decided <;> rfl

theorem trA3_aw {Nonce : Type} (pcall : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractCoreReq.State)
    (tr : AbstractCoreReq.Transition Nonce)
    (ctx : CoreReqAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (x : AbstractCoreReq.Node) (now : Time) :
    trA3 pcall crypto st tr ctx l (aw x) now =
      aw (trA3 pcall crypto st tr ctx l x now) := by
  unfold trA3
  dsimp only
  rw [admit_aw]
  cases l with
  | interrupt => rfl
  | timeout _ => exact learn_aw _ _ _ _ _
  | message _ _ _ _ => exact learn_aw _ _ _ _ _

theorem tr_next_other_eq {Nonce : Type}
    (pcall : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : AbstractCoreReq.State)
    (tr : AbstractCoreReq.Transition Nonce)
    (dest : NodeID) (ctx : CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) (hl : ∀ t, l ≠ .timeout t)
    (node : AbstractCoreReq.Node) :
    let now := AbstractCoreReq.stepNow st dest node
    AbstractCoreReq.nextNodeLocal pcall crypto codec st tr node =
      AbstractCoreReq.install
        (AbstractCoreReq.raise (AbstractCoreReq.track (AbstractCoreReq.mark
            (trA3 pcall crypto st tr ctx l (trA2 (aw node) ctx now) now)
              (ctx.proposed))
          (ctx.entered) (ctx.voting)) (ctx.certified))
        (ctx.installed ()) := by
  intro now
  rw [trA2_aw, trA3_aw, mark_aw, track_aw, raise_aw, install_aw]
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  cases l with
  | timeout _ => exact (hl _ rfl).elim
  | interrupt => rfl
  | message _ _ _ _ => rfl

theorem interp_pre3 (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (ctx : CoreReqAPI.Context)
    (now : Time) :
    interpretNodeHelper codec (pre3 node ctx now) =
      trA2 (interpretNodeHelper codec node) ctx now := by
  have hA := interp_adopt codec node (ctx.newCertificate) now
  have hR := interp_release codec
    (CoreReqImplementation.adopt node (ctx.newCertificate) now)
    (ctx.executed)
  unfold pre3 trA2
  dsimp only
  rcases hd : ctx.decided with _ | ⟨s, ks⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [hR.1, hA.1]
  · simp only [Option.isSome_some, ↓reduceIte, Option.get!_some]
    rw [(interp_unflight codec _ _ _).1, hR.1, hA.1]

theorem node_next_other {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (h1 : Invar crypto addr codec cparams st)
    (h2 : (match tr with
      | .local_ _ _ (.timeout _) => False
      | .local_ _ _ _ => True
      | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    let ast := aState codec cparams st
    let atr := aTrans crypto addr codec cparams st tr
    match tr with
    | .local_ dest _ _ =>
      interpretNodeHelper codec (stepHandle crypto codec st tr).1 =
        AbstractCoreReq.nextNodeLocal (privateCall crypto codec)
          crypto codec ast atr (interpretNodeHelper codec st.nodes[dest]!.get!)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨hl, hd, hs, -⟩ := h2
  simp only
  have hl' : ∀ t, l ≠ .timeout t := by intro t ht; subst ht; exact hl
  have hinv := mc_nodeInvarAt h1 dest hd hs
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hnet :=
    (procedures_netSys crypto (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed (stepTime st dest) (fun _ _ _ => { force := fun _ => true })).1
  have hev : match (stepInput crypto st (.local_ dest ctx l)).evt with
      | .timeout _ => False | _ => True := by
    cases l <;> simp_all [stepInput, EnumeratedNetwork.transitionEvent]
  have hO := handle_other_below codec st.nodes[dest]!.get!
    (stepInput crypto st (.local_ dest ctx l)) hev hnet (size_honest hinv.size)
  have hNow := tr_stepNow crypto (addr := addr) codec cparams st h1 dest hd hs
    (stepInput crypto st (.local_ dest ctx l)) rfl
  simp only [stepHandle]
  rw [hO.1, tr_next_other_eq (privateCall crypto codec) crypto codec _ _ dest
    ctx l hb hl']
  rw [hNow.1]
  have hpar : (aState codec cparams st).extra.params =
      interpretParams st.nodes := rfl
  have hlen := mc_a_nodes_length codec cparams st
  have hevt : (stepInput crypto st (.local_ dest ctx l)).evt =
      EnumeratedNetwork.transitionEvent crypto
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)).base := by
    rw [hb]; rfl
  have hctx : (stepInput crypto st (.local_ dest ctx l)).ctx = ctx := rfl
  have hclk : (stepInput crypto st (.local_ dest ctx l)).sys.clock () =
      stepTime st dest := rfl
  have hNow2 := hNow.2
  have hnt : st.nodes[dest]!.get!.time ≤ stepTime st dest := hinv.time
  generalize stepInput crypto st (.local_ dest ctx l) =
      rt at hO hevt hctx hclk hNow2 hev ⊢
  generalize aTrans crypto addr codec cparams st (.local_ dest ctx l) =
      atr at hb hevt ⊢
  generalize stepTime st dest = T at hclk hNow2 hnt ⊢
  generalize st.nodes[dest]!.get! = n at hinv hO hNow2 hnt ⊢
  have hE2 : interpretNodeHelper codec (pre3 (woke n) ctx T) =
      trA2 (aw (interpretNodeHelper codec n)) ctx T := interp_pre3 codec _ _ _
  have hP3 := pre3_same (woke n) ctx T
  have hiss3 : (pre3 (woke n) ctx T).params.issuers =
      (interpretParams st.nodes).issuers := by
    rw [hP3.1.1]; exact hinv.issuers
  have hAd :=
    interp_admit crypto codec (interpretParams st.nodes) (pre3 (woke n) ctx T)
      (interpretParams st.nodes).issuers rt hiss3
      ⟨by rw [hP3.1.1]; exact hinv.capacity.symm, by
           rw [hP3.1.1]; exact hinv.allotment.symm⟩
  have htm : (if rt.sys.clock () > (pre3 (woke n) ctx T).time then
      rt.sys.clock () else (pre3 (woke n) ctx T).time) = T := by
    rw [hclk, hP3.1.2.1]
    exact tr_max _ _ hnt
  have hE3 :
      interpretNodeHelper codec (preA codec n rt) =
      trA3 (privateCall crypto codec) crypto
        (aState codec cparams st) atr ctx l
        (trA2 (aw (interpretNodeHelper codec n)) ctx T) T := by
    rw [← hE2]
    cases l with
    | timeout t => exact (hl' t rfl).elim
    | interrupt =>
      have hevI : rt.evt = .interrupt := by rw [hevt, hb]; rfl
      have hPA : preA codec n rt =
          CoreReqImplementation.admit_ codec (pre3 (woke n) ctx T) rt := by
        simp only [preA, hevI, hNow2, hctx]
      rw [hPA, hAd.1, htm]
      simp only [trA3, hpar, ← hevt, hctx]
    | message c src m p =>
      have hevM : rt.evt = .message m
          (EnumeratedNetwork.signMessages crypto p src) := by
        rw [hevt, hb]; rfl
      have hPA : preA codec n rt = CoreReqImplementation.learn codec
            (CoreReqImplementation.admit_ codec (pre3 (woke n) ctx T) rt)
              rt T := by
        simp only [preA, hevM, hNow2, hctx]
      rw [hPA]
      have hLe := interp_learn codec (privateCall crypto codec)
        (CoreReqImplementation.admit_ codec (pre3 (woke n) ctx T) rt) rt atr T
          rfl (by rw [hb]; exact hctx.symm)
      rw [hLe.1, hAd.1, htm]
      simp only [trA3, hpar, ← hevt, hctx]
  unfold postOf preM
  rw [interp_install, (interp_raise codec _ _).1, (interp_track codec _ _ _).1,
    (interp_mark codec _ _).1, hE3, hctx]

theorem tr_set_get_self {α : Type} (l : List (Option α))
    (i : Nat) (a : α) (h : i < l.length) : (l.set i (some a))[i]! = some a := by
  rw [getElem!_pos _ i (by simpa using h)]
  simp

theorem node_next_local {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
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
      interpretNodeHelper codec st'.nodes[dest]!.get! =
        AbstractCoreReq.nextNodeLocal (privateCall crypto codec)
          crypto codec ast atr (interpretNodeHelper codec st.nodes[dest]!.get!)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h2.elim
  obtain ⟨hd, hs⟩ := h2
  have hsh := nextState_shape crypto (addr := addr) codec st (.local_ dest ctx l) h1.dir
  simp only at hsh ⊢
  by_cases hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
      Transition Nonce)
  · rw [ite_eq_left hok] at hsh
    rw [hsh.1, tr_set_get_self _ _ _ hd]
    refine ⟨by simpa using hd, rfl, ?_⟩
    simp only [Option.get!_some]
    cases l with
    | timeout t =>
      exact node_next_timeout crypto (addr := addr) codec cparams st
          (.local_ dest ctx (.timeout t)) h1 ⟨trivial, hok⟩
    | interrupt =>
      exact node_next_other crypto (addr := addr) codec cparams st
          (.local_ dest ctx .interrupt) h1 ⟨trivial, hok⟩
    | message c s m p =>
      exact node_next_other crypto (addr := addr) codec cparams st
        (.local_ dest ctx (.message c s m p)) h1 ⟨trivial, hok⟩
  · rw [ite_eq_right hok] at hsh
    rw [hsh.1]
    refine ⟨hd, hs, ?_⟩
    have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
    cases l with
    | timeout t =>
      have ht : t > (aState codec cparams st).time := by
        simp only [aState, ProofBuilder.interpretStateExtra]
        exact Nat.lt_of_not_le (fun h => hok ⟨hd, hs, h⟩)
      simp only [AbstractCoreReq.nextNodeLocal, hb]
      rw [ite_eq_left (Or.inr ht)]
    | interrupt => exact (hok ⟨hd, hs, trivial⟩).elim
    | message c s m p => exact (hok ⟨hd, hs, trivial⟩).elim

theorem nodes_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (h : Invar crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    (aState codec cparams st').nodes =
      (aNext crypto codec (aState codec cparams st)
          (aTrans crypto addr codec cparams st tr)).nodes := by
  intro st'
  have hsh := nextState_shape crypto (addr := addr) codec st tr h.dir
  have hlen' : st'.nodes.length = st.nodes.length := by
    show (nextSt crypto addr codec st tr).nodes.length = st.nodes.length
    rcases mc_step_cases crypto (addr := addr) codec st tr h.dir with ⟨hn, -⟩ | hl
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
          Transition Nonce) |> fun t => match t with
            | .global g' => g' | .local_ _ _ _ => g) := by
      simp only [aTrans, NetworkAbstraction.filterTransition]
      split <;> rfl
    rw [hb]
    apply List.ext_getElem!_option _ _
        (by rw [mc_a_nodes_length, mc_a_nodes_length, hlen'])
    intro i _
    rw [mc_a_nodes_getElem!, mc_a_nodes_getElem!, hn]
  · rw [mc_aTrans_base]
    apply List.ext_getElem!_option _ _ (by rw [mc_a_nodes_length,
                                            ProofBuilder.nextNodes_spec,
      mc_a_nodes_length, hlen'])
    intro i _
    rw [mc_a_nodes_getElem!, tr_nextNodes_get, mc_a_nodes_getElem!]
    unfold AbstractCoreReq.nextNode
    simp only [mc_aTrans_base]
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

end CoreReqRemoveNetwork
