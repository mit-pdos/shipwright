import ABC.Dissem.Leaf.Invariant
import ABC.Dissem.Properties
import Async.Link.AbstractProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.DissemRemoveNetwork

def absNode (n : Node) : AbstractDissem.Node :=
  { recorded := n.recorded, notified := n.notified }

def proposalOf (nodes : List (Option Node)) (s : NodeID) : Option ByteArray :=
  match nodes[s]? with
  | some (some n) => n.proposed
  | _ => none

def interpretExtra (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node) :
    AbstractDissem.ExtraState :=
  { leader := leaderOf params, proposal := proposalOf st.nodes
      (leaderOf params) }

def interpretNode (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (id : NodeID) (n : Node) : AbstractDissem.Node :=
  absNode n

def label (n' : Node) : AbstractDissem.ExtraTransition :=
  { record := n'.recorded, notify := n'.notified }

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (tr : Network.Transition DissemAPI.Context Nonce) :
    AbstractDissem.ExtraTransition :=
  match tr with
  | .local_ dest ctx l =>
    match st.nodes[dest]? with
    | some (some n) => label (stepNode codec n (ABCLemmas.inp crypto st ctx
        (Network.transitionEvent crypto (.local_ dest ctx l))))
    | _ => .noop
  | .global _ => .noop

abbrev interp (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node) :
    AbstractDissem.State :=
  ProofBuilder.interpretStateExtra codec params interpretExtra interpretNode st

theorem interp_nodes (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node) :
    (interp codec params st).nodes = st.nodes.map (Option.map absNode) := by
  apply List.ext_getElem
  · simp [ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes,
      Dafny.Seq.getElem_gen, List.getElem_map]
    split <;> simp_all [interpretNode]

theorem interp_extra (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node) :
    (interp codec params st).extra = interpretExtra codec params st :=
  rfl

theorem honest_interp (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (i : NodeID) (ni : Node) (h : HonestNode st.nodes i ni) :
    HonestNode (interp codec params st).nodes i (absNode ni) := by
  rw [interp_nodes, honestNode_map]; exact ⟨ni, h, rfl⟩

theorem honest_interp_inv (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (i : NodeID) (a : AbstractDissem.Node)
    (h : HonestNode (interp codec params st).nodes i a) :
    ∃ ni, HonestNode st.nodes i ni ∧ a = absNode ni := by
  rw [interp_nodes, honestNode_map] at h
  obtain ⟨ni, h, rfl⟩ := h
  exact ⟨ni, h, rfl⟩

theorem honestLeader_iff (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node) :
    AbstractDissem.HonestLeader (interp codec params st) ↔
      ∃ nl, HonestNode st.nodes (leaderOf params) nl := by
  unfold AbstractDissem.HonestLeader
  rw [interp_extra]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨nl, hl, -⟩ := honest_interp_inv codec params st _ a ha
    exact ⟨nl, hl⟩
  · rintro ⟨nl, hl⟩
    exact ⟨_, honest_interp codec params st _ nl hl⟩

theorem proposalOf_honest {nodes : List (Option Node)} {s : NodeID} {n : Node}
    (h : HonestNode nodes s n) : proposalOf nodes s = n.proposed := by
  unfold proposalOf; unfold HonestNode at h; rw [h]

theorem proposalOf_absent {nodes : List (Option Node)} {s : NodeID}
    (h : ¬ ∃ n, HonestNode nodes s n) : proposalOf nodes s = none := by
  unfold proposalOf
  split
  · rename_i n hn; exact absurd ⟨n, hn⟩ h
  · rfl

theorem record_leader {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st) (n : Node) (dest : NodeID)
    (hn : HonestNode st.nodes dest n) (ctx : DissemAPI.Context) (w : ByteArray)
    (emsg : Network.Message) (esigs : List ByteArray) (hr : recordNow codec
      (nverify crypto st) (propNode n ctx) emsg esigs = some w)
    (nl : Node) (hl : HonestNode st.nodes (leaderOf params) nl) :
    nl.proposed = some w := by
  have hlead : n.params.leader = leaderOf params := (hI.params_eq dest n hn).1
  obtain ⟨-, -, hv⟩ := recordNow_some _ _ _ _ _ _ hr
  rw [propNode_params, hlead] at hv
  unfold DissemImplementation.proposalValid at hv
  split at hv
  · simp only [Bool.and_eq_true] at hv
    have he := nverify_honest crypto hl hv.2
    obtain ⟨v', hv', henc⟩ := hI.signed _ _ _ he hl
    have hw := ABCLemmas.enc_injective hinv henc
    simp only [DissemMessage.Message.propose.injEq] at hw
    rw [hw]; exact hv'
  · cases hv

theorem interpretTransition_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (params : List (Option DissemAPI.Parameters))
    (st : Network.State Node) (dest : NodeID) (ctx : DissemAPI.Context)
    (l : Network.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes dest n) :
    interpretTransition crypto codec params st (.local_ dest ctx l) =
      label (after crypto codec st dest ctx l n) := by
  unfold interpretTransition
  unfold HonestNode at hn
  simp only [hn]

theorem step_node {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st) (dest : NodeID)
    (ctx : DissemAPI.Context) (l : Network.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes dest n) :
    AbstractDissem.nextNode (interp codec params st)
        ({ base := .local_ dest ctx l,
           abs := label (after crypto codec st dest ctx l n) } :
          AbstractDissem.Transition Nonce) dest (absNode n) =
      absNode (after crypto codec st dest ctx l n) := by
  rcases l with _ | ⟨src, msg, presigs⟩
  ·
    have he : Network.transitionEvent crypto
        (.local_ dest ctx (.interrupt : Network.LocalTransition Nonce)) =
        .interrupt := rfl
    simp only [AbstractDissem.nextNode, after, he]
    simp only [absNode, stepNode, inpAt, ABCLemmas.inp, propNode_recorded,
      propNode_notified]
  ·
    have he : Network.transitionEvent crypto
        (.local_ dest ctx (.message src msg presigs)) =
        .message msg (Network.signMessages crypto presigs src) := rfl
    simp only [AbstractDissem.nextNode, ↓reduceIte, after, he]
    have hst : stepNode codec n (inpAt crypto st ctx
        (.message msg (Network.signMessages crypto presigs src))) =
        msgNode codec (nverify crypto st)
          (propNode n ctx) msg (Network.signMessages crypto presigs src) := by
      rw [← nsys_verify hI hn ctx]; rfl
    rw [hst]
    generalize Network.signMessages crypto presigs src = esigs
    unfold AbstractDissem.notifyStep AbstractDissem.recordStep
    simp only [label, absNode, msgNode_notified, msgNode_recorded,
      propNode_notified, propNode_recorded]
    rcases Option.eq_none_or_eq_some n.recorded with hr | ⟨w, hr⟩
    · rcases Option.eq_none_or_eq_some (recordNow codec (nverify crypto st)
          (propNode n ctx) msg esigs) with h | ⟨v, h⟩
      · simp [hr, h]
      · have hg : AbstractDissem.HonestLeader (interp codec params st) →
            (interp codec params st).extra.proposal = some v := by
          intro hl
          obtain ⟨nl, hnl⟩ := (honestLeader_iff codec params st).1 hl
          rw [interp_extra]
          simp only [interpretExtra]
          rw [proposalOf_honest hnl]
          exact record_leader crypto hinv params st hI n dest hn ctx v msg
            esigs h nl hnl
        simp [hr, h]
        exact hg
    · have hnone : recordNow codec (nverify crypto st)
          (propNode n ctx) msg esigs = none := by
        rcases Option.eq_none_or_eq_some (recordNow codec (nverify crypto st)
          (propNode n ctx) msg esigs) with h | ⟨v, h⟩
        · exact h
        · have := (recordNow_some _ _ _ _ _ _ h).1
          rw [propNode_recorded, hr] at this; cases this
      simp [hr, hnone]

theorem step_extra {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option DissemAPI.Parameters))
    (st : Network.State Node) (hI : Invar crypto addr codec params st)
    (dest : NodeID)
    (ctx : DissemAPI.Context) (l : Network.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes dest n) : interpretExtra codec params
        (Network.nextState crypto addr (handler codec) st
            (.local_ dest ctx l)) =
      AbstractDissem.nextExtra (interp codec params st)
        ({ base := .local_ dest ctx l,
           abs := label (after crypto codec st dest ctx l n) } :
          AbstractDissem.Transition Nonce) := by
  have hpar := hI.params_eq dest n hn
  rw [nextState_eq crypto codec st addr dest ctx l n hn]
  unfold interpretExtra AbstractDissem.nextExtra
  simp only [interp_extra, interpretExtra]
  have hp' : (after crypto codec st dest ctx l n).proposed =
      (propNode n ctx).proposed := by
    simp only [after]; rw [stepNode_proposed]; rfl
  by_cases hd : dest = leaderOf params
  · subst hd
    have hl : AbstractDissem.HonestLeader (interp codec params st) :=
      (honestLeader_iff codec params st).2 ⟨n, hn⟩
    have h1 : proposalOf (st.nodes.set (leaderOf params)
        (some (after crypto codec st (leaderOf params) ctx l n)))
        (leaderOf params) = (propNode n ctx).proposed := by
      rw [proposalOf_honest ((ABCLemmas.honestNode_set hn.lt).2
        (Or.inl ⟨rfl, rfl⟩)), hp']
    simp only [h1, proposalOf_honest hn]
    rw [propNode_proposed]
    have hid : n.params.id = n.params.leader := by rw [hpar.2.2.2, hpar.1]
    cases hp : n.proposed <;> cases hc : ctx.propose ()
    · simp [proposeNow, hp, hc]
    · simp [proposeNow, hp, hc, hid, hl]
    · simp [proposeNow, hp, hc]
    · simp [proposeNow, hp, hc]
  · have h1 : proposalOf (st.nodes.set dest
        (some (after crypto codec st dest ctx l n))) (leaderOf params) =
        proposalOf st.nodes (leaderOf params) := by
      unfold proposalOf
      rw [List.getElem?_set_ne hd]
    rw [h1]
    cases ctx.propose () <;> simp [hd]

theorem frame_extra {Nonce : Type} (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (tr : Network.Transition DissemAPI.Context Nonce)
    (a : AbstractDissem.ExtraTransition)
    (hc : ¬ ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n) :
    AbstractDissem.nextExtra (interp codec params st)
      ({ base := tr, abs := a } : AbstractDissem.Transition Nonce) =
      interpretExtra codec params st := by
  unfold AbstractDissem.nextExtra
  rcases tr with g | ⟨dest, ctx, l⟩
  · rfl
  · simp only
    cases ctx.propose () with
    | none => rfl
    | some v =>
      change (if _ then _ else (interp codec params st).extra) =
        (interp codec params st).extra
      rw [ite_eq_right_iff]
      rintro ⟨hd, hl, -⟩
      obtain ⟨nl, hnl⟩ := (honestLeader_iff codec params st).1 hl
      rw [interp_extra] at hd
      exact absurd ⟨dest, ctx, l, nl, rfl, by rw [hd]; exact hnl⟩ hc

theorem nextExtra_eq {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option DissemAPI.Parameters))
    (st : Network.State Node) (tr : Network.Transition DissemAPI.Context Nonce)
    (hI : Invar crypto addr codec params st) : (interp codec params
      (Network.nextState crypto addr (handler codec) st tr)).extra =
      (AbstractDissem.next (interp codec params st)
        ({ base := tr,
           abs := interpretTransition crypto codec params st tr } :
          AbstractDissem.Transition Nonce)).extra := by
  rw [AbstractDissem.next_extra, interp_extra]
  by_cases hc : ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n
  · obtain ⟨dest, ctx, l, n, rfl, hn⟩ := hc
    rw [interpretTransition_ok crypto codec params st dest ctx l n hn]
    exact step_extra crypto codec params st hI dest ctx l n hn
  · rw [frame_extra codec params st tr _ hc]
    obtain ⟨h1, -, -⟩ := ABCLemmas.nextState_frame crypto addr (handler codec)
      st tr (ABCLemmas.not_ok_cases st tr hc)
    simp only [interpretExtra, h1]

theorem nextNodes {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (tr : Network.Transition DissemAPI.Context Nonce)
    (hI : Invar crypto addr codec params st) : (interp codec params
      (Network.nextState crypto addr (handler codec) st tr)).nodes =
      (AbstractDissem.next (interp codec params st)
        ({ base := tr,
           abs := interpretTransition crypto codec params st tr } :
          AbstractDissem.Transition Nonce)).nodes := by
  apply List.ext_getElem?
  intro k
  rw [AbstractDissem.next_getElem?, interp_nodes, interp_nodes]
  by_cases hc : ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n
  · obtain ⟨dest, ctx, l, n, rfl, hn⟩ := hc
    have hab := step_node crypto hinv params st hI dest ctx l n hn
    rw [interpretTransition_ok crypto codec params st dest ctx l n hn]
    rw [nextState_eq crypto codec st addr dest ctx l n hn]
    simp only [List.getElem?_map, List.getElem?_set]
    by_cases hk : dest = k
    · subst hk
      have := hn
      unfold HonestNode at this
      simp only [hn.lt, ↓reduceIte, this, Option.map_some]
      rw [hab]
    · simp only [hk, ↓reduceIte]
      cases st.nodes[k]? with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some m =>
          simp only [Option.map_some]
          rcases l with _ | ⟨src, msg, presigs⟩ <;>
            simp [AbstractDissem.nextNode, hk]
  · obtain ⟨h1, -, -⟩ := ABCLemmas.nextState_frame crypto addr (handler codec)
      st tr (ABCLemmas.not_ok_cases st tr hc)
    rw [h1]
    simp only [List.getElem?_map]
    cases hk : st.nodes[k]? with
    | none => rfl
    | some o =>
      cases o with
      | none => rfl
      | some m =>
        simp only [Option.map_some]
        congr 1
        unfold AbstractDissem.nextNode
        split
        · rename_i dest ctx src msg presigs hb
          simp only at hb
          subst hb
          rw [ite_eq_right]
          rintro rfl
          exact hc ⟨_, ctx, _, m, rfl, hk⟩
        · rfl

theorem queryValid (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters)) (st : Network.State Node)
    (id : NodeID) (evt : Event) (n : Node) (hn : st.nodes[id]! = some n)
    (input : Async.ProgramQuery.Input LazySignature) :
    AbstractDissem.QueryValid (interp codec params st) id evt
      (DissemImplementation.interface codec n input) := by
  have hn' : HonestNode st.nodes id n := honestNode_iff_getElem!.2 hn
  unfold AbstractDissem.QueryValid
  rw [interp_nodes, ifHonest_of_honestNode (honestNode_map.2 ⟨n, hn', rfl⟩)]
  rfl

theorem init_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option DissemAPI.Parameters))
    (hP : DissemAPI.implParamsOkAt (crypto.directory addr) params)
    (hA : _root_.ProofBuilder.Params.Agree DissemAPI.Parameters.leader params)
    (st : Network.State Node)
    (hinit : Network.Init DissemImplementation.init params st) :
    Invar crypto addr codec params st ∧ ProofBuilder.PublicInit
        (S := AbstractDissem.sig AbstractDissem.PrivateCall
        Message) params AbstractDissem.Init (interp codec params st) := by
  have hhon := init_honest params st hinit
  refine ⟨invar_init crypto addr codec params hP hA st hinit, ?_, ?_, ?_⟩
  · intro i p hp
    exact leaderOf_ok params hA i p hp
  · intro id node hnode
    rw [interp_nodes, honestNode_map] at hnode
    obtain ⟨n, hn, rfl⟩ := hnode
    obtain ⟨q, -, rfl⟩ := hhon id n hn
    rfl
  · show proposalOf st.nodes (leaderOf params) = none
    unfold proposalOf
    split
    · rename_i n hx
      obtain ⟨q, -, rfl⟩ := hhon _ n hx
      rfl
    · rfl

theorem recordNow_congr (codec : Codec.Bytes Message)
    (vf vf' : Async.NodeRuntime.Verifier)
    (hv : ∀ j m s, vf j (codec.enc m) s () = vf' j (codec.enc m) s ())
    (n : Node) (emsg : Network.Message) (esigs : List ByteArray) :
    recordNow codec vf n emsg esigs = recordNow codec vf' n emsg esigs := by
  unfold recordNow DissemImplementation.proposalValid
  rcases esigs with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [hv]

theorem stepNode_congr (codec : Codec.Bytes Message) (n : Node) (i i' : AInput)
    (hctx : i.ctx = i'.ctx) (hevt : i.evt = i'.evt)
    (hv : ∀ j m s, (nsys n i).verify j (codec.enc m) s () =
      (nsys n i').verify j (codec.enc m) s ()) :
    stepNode codec n i = stepNode codec n i' ∧
      stepBuf codec n i = stepBuf codec n i' := by
  unfold stepNode stepBuf msgNode msgBuf
  rw [hctx, hevt]
  split
  · exact ⟨rfl, rfl⟩
  · rw [recordNow_congr codec _ _ hv]
    exact ⟨rfl, rfl⟩

theorem step_validEncoding (codec : Codec.Bytes Message) (n : Node)
    (i : AInput) (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign) (henv : i.env = ∅) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (handler codec n i).2 := by
  rw [handler_eq codec n i htr hsign, henv]
  intro tx htx
  simp only [Finset.empty_union] at htx
  rcases mem_stepBuf codec n i tx htx with ⟨v, d, -, -, rfl⟩ |
      ⟨-, -, -, -, -, -, rfl⟩
  · refine ⟨⟨_, rfl⟩, fun k hk => ?_⟩
    simp only [propTx, List.length_cons, List.length_nil] at hk
    rcases (by omega : k = 0) with rfl
    exact ⟨_, rfl⟩
  · refine ⟨⟨_, rfl⟩, fun k hk => ?_⟩
    simp [wakeTx] at hk

theorem handler_env (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign) :
    handler codec n i = ((handler codec n { i with env := ∅ }).1,
      i.env ∪ (handler codec n { i with env := ∅ }).2) := by
  rw [handler_eq codec n i htr hsign,
    handler_eq codec n { i with env := ∅ } htr hsign]
  simp only [Finset.empty_union]
  rfl

theorem handler_filter {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (hinv : Codec.Invertible codec) (n : Node)
    (i : AInput) (honest : List Bool) (signed shared : Finset Envelope) :
    handler codec n
        { i with sys := Network.procedures crypto honest signed shared } =
      handler codec n
        { i with sys :=
          { Network.procedures crypto honest signed shared with
            verify := Network.verifyKey crypto honest
              (ProofBuilder.signedFilter codec signed),
            threshold := (Network.procedures crypto honest signed
              (ProofBuilder.signedFilter codec shared)).threshold } } := by
  have hd : ∀ m : Message, (codec.dec (codec.enc m)).isSome = true :=
    fun m => by rw [ABCLemmas.dec_enc hinv]; rfl
  rw [handler_eq codec n _ rfl rfl, handler_eq codec n _ rfl rfl]
  obtain ⟨h1, h2⟩ := stepNode_congr codec n
    { i with sys := Network.procedures crypto honest signed shared }
    { i with sys :=
        { Network.procedures crypto honest signed shared with
          verify := Network.verifyKey crypto honest
            (ProofBuilder.signedFilter codec signed),
          threshold := (Network.procedures crypto honest signed
            (ProofBuilder.signedFilter codec shared)).threshold } }
    rfl rfl (fun j m s => by
      simp only [nsys, Async.Runtime.Procedures.atNodes_verify,
        Network.procedures,
        ABCLemmas.verifier_verifyKey_signedFilter codec crypto honest signed _ j
          _ (hd m)])
  rw [h1, h2]

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (hinv : Codec.Invertible codec) :
    ProofBuilder.ProgramHandleValid
      (ProofBuilder.networkProgram DissemImplementation.leaf)
      DissemImplementation.interface crypto codec Eq Eq := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed shared
  refine ⟨?_, ?_, ?_, nofun, rfl⟩
  · exact handler_env codec node
      { inputb with sys := Network.procedures crypto honest signed shared } rfl
      rfl
  · exact step_validEncoding codec node
      { inputb with sys := Network.procedures crypto honest signed shared,
                    env := ∅ } rfl rfl rfl
  · exact handler_filter crypto codec hinv node inputb honest signed shared

end Async.DissemRemoveNetwork
