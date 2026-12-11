import Lib4H.RClients.Network
import Lib4H.RClients.Spec
import Framework.Netaux.NodeDirectory
import Framework.Link.AbstractProof
import Framework.Pbftaux.Spec.SpecLibrary

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum View ViewValue ViewProof Value)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace RClientsRemoveNetwork

abbrev Key := RClientsAPI.Key

def privateCall (codec : Codec.Bytes RClientsImplementation.Message) :
    AbstractRClients.PrivateCall :=
  { relay := AbstractRClients.relayOf codec }

noncomputable def interpretNode (n : RClientsImplementation.Node) :
    AbstractRClients.Node :=
  { held := n.held, arrivals := n.arrivals, inflight := n.inflight,
    load := n.load, allocation := n.allocation, proposedIn := n.proposedIn,
    decided := n.decided, ledger := n.ledger, casts := n.castsG.out }

def interpretParams (params : List (Option RClientsAPI.Parameters)) :
    RClientsAPI.PublicParameters :=
  match params.find? Option.isSome with
  | some (some p) => p.toPublicParameters
  | _ => default

theorem interpretParams_eq (cparams : List (Option RClientsAPI.Parameters))
    (hag : ProofBuilder.Params.Agree
      (fun p : RClientsAPI.Parameters => p.toPublicParameters) cparams)
    (i : Nat) (p : RClientsAPI.Parameters) (hp : HonestNode cparams i p) :
    p.toPublicParameters = interpretParams cparams := by
  obtain ⟨pub, hpub⟩ := hag
  rw [show p.toPublicParameters = pub from hpub i p hp]
  unfold interpretParams
  rcases hf : cparams.find? Option.isSome with _ | x
  · rw [List.find?_eq_none] at hf
    have := hf (some p) (List.mem_of_getElem? hp)
    simp at this
  · have hx := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    rcases x with _ | q
    · simp at hx
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
      exact (hpub j q hj).symm

def interpretExtra (_codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters))
    (_st : RClientsNetwork.State) : AbstractRClients.ExtraState :=
  { params := interpretParams cparams }

noncomputable def interpretNodeAt
    (_codec : Codec.Bytes RClientsImplementation.Message)
    (_cparams : List (Option RClientsAPI.Parameters))
    (_st : RClientsNetwork.State) (_id : NodeID)
    (n : RClientsImplementation.Node) : AbstractRClients.Node :=
  interpretNode n

def interpretTransition {Nonce : Type} (_crypto : Cryptosystem Nonce)
    (_addr : EnumeratedNetwork.Addresses _crypto.members)
    (_codec : Codec.Bytes RClientsImplementation.Message)
    (_cparams : List (Option RClientsAPI.Parameters))
    (_st : RClientsNetwork.State) (_tr : RClientsNetwork.Transition Nonce) :
    AbstractRClients.ExtraTransition :=
  ()

theorem releaseKey_interpret (n : RClientsImplementation.Node) (key : Key) :
    interpretNode (RClientsImplementation.releaseKey n key) =
      AbstractRClients.releaseKey (interpretNode n) key := by
  unfold RClientsImplementation.releaseKey AbstractRClients.releaseKey
  by_cases h : key ∈ n.held
  · simp only [h, ↓reduceIte, interpretNode]
    rfl
  · simp only [h, ↓reduceIte, interpretNode]

theorem release_interpret (n : RClientsImplementation.Node) (keys : List Key) :
    interpretNode (RClientsImplementation.release n keys) =
      AbstractRClients.release (interpretNode n) keys := by
  induction keys generalizing n with
  | nil =>
    rw [RClientsImplementation.release]
    simp [AbstractRClients.release]
  | cons k ks ih =>
    rw [RClientsImplementation.release]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    rw [ih, releaseKey_interpret]
    simp [AbstractRClients.release]

theorem unflightDecided_interpret (n : RClientsImplementation.Node)
    (d : Option (Nat × Option Key)) :
    interpretNode (RClientsImplementation.unflightDecided n d) =
      AbstractRClients.unflightDecided (interpretNode n) d := by
  rcases d with _ | ⟨_, _ | key⟩
  · rfl
  · rfl
  · rfl

theorem mark_interpret (n : RClientsImplementation.Node)
    (p : Option (View × Option Key)) :
    interpretNode (RClientsImplementation.mark n p) =
      AbstractRClients.mark (interpretNode n) p := by
  rcases p with _ | ⟨v, _ | key⟩
  · rfl
  · rfl
  · unfold RClientsImplementation.mark AbstractRClients.mark
    by_cases h : n.held.contains key = true
    · simp only [interpretNode, h, ↓reduceIte]
    · simp only [interpretNode, h, Bool.false_eq_true, ↓reduceIte]

theorem firstProposable_interpret (n : RClientsImplementation.Node) (v : View)
    (expected : RClientsAPI.ExpectedQ) (i : Nat) :
    RClientsImplementation.firstProposable n v expected i =
      AbstractRClients.firstProposable (interpretNode n) v expected i := by
  induction hk : n.arrivals.length - i using Nat.strong_induction_on
    generalizing i with
  | _ k ih =>
    rw [RClientsImplementation.firstProposable,
      AbstractRClients.firstProposable]
    by_cases hi : i ≥ n.arrivals.length
    · have hi' : i ≥ (interpretNode n).arrivals.length := hi
      simp only [hi, hi', ↓reduceDIte]
    · have hi' : ¬ i ≥ (interpretNode n).arrivals.length := hi
      simp only [hi, hi', ↓reduceDIte]
      have hrec := ih (n.arrivals.length - (i + 1)) (by omega) (i + 1) rfl
      rw [hrec]
      rfl

theorem offered_eq (codec : Codec.Bytes RClientsImplementation.Message)
    (ctx : RClientsAPI.Context) (evt : Event) :
    RClientsImplementation.offered codec evt ctx.incoming ctx.readRequest =
      AbstractRClients.offered (privateCall codec) ctx evt := by
  rcases evt with t | _ | ⟨msg, sigs⟩
  · rfl
  · rfl
  · rcases hd : codec.dec msg with _ | ⟨p⟩ <;>
      simp [RClientsImplementation.offered, AbstractRClients.offered,
        privateCall, AbstractRClients.relayOf, hd]

theorem admits_eq (m : RClientsImplementation.Node)
    (expected : RClientsAPI.ExpectedQ) (wf : Runtime.Message → Bool)
    (c : CoreAPI.Candidate) :
    RClientsImplementation.admits m expected wf c =
      if AbstractRClients.AdmitOk m.params.toPublicParameters
          (interpretNode m) expected wf (some c) then
        some (c.key, c.val, c.proof)
      else none := by
  have ha : AbstractRClients.allocation (interpretNode m) c.key.1 =
      RClientsImplementation.allocation m c.key.1 := rfl
  unfold RClientsImplementation.admits AbstractRClients.AdmitOk
  simp only [ha]
  by_cases h1 : c.key.1 ≥ m.params.issuers
  · rw [ite_eq_left h1, ite_eq_right]
    rintro ⟨h, -⟩
    exact absurd h (Nat.not_lt.2 h1)
  rw [ite_eq_right h1]
  by_cases h2 : c.key ∈ m.held
  · rw [ite_eq_left h2, ite_eq_right]
    rintro ⟨-, h, -⟩
    exact h h2
  rw [ite_eq_right h2]
  by_cases h3 : c.key.2 < expected c.key.1
  · rw [ite_eq_left h3, ite_eq_right]
    rintro ⟨-, -, h, -⟩
    exact absurd h (Nat.not_le.2 h3)
  rw [ite_eq_right h3]
  by_cases h4 : wf (ClientValueCodec.decode c.val).pay = true
  · rw [ite_eq_right (by simp [h4])]
    by_cases h5 : m.load ≥ m.params.capacity
    · rw [ite_eq_left h5, ite_eq_right]
      rintro ⟨-, -, -, -, h, -⟩
      exact absurd h (Nat.not_lt.2 h5)
    rw [ite_eq_right h5]
    by_cases h6 : RClientsImplementation.allocation m c.key.1 ≥
        m.params.allotment
    · rw [ite_eq_left h6, ite_eq_right]
      rintro ⟨-, -, -, -, -, h, -⟩
      exact absurd h (Nat.not_lt.2 h6)
    rw [ite_eq_right h6]
    by_cases h7 : c.ok () = true
    · rw [ite_eq_right (by simp [h7]), ite_eq_left]
      exact ⟨Nat.lt_of_not_le h1, h2, Nat.le_of_not_lt h3, h4,
        Nat.lt_of_not_le h5, Nat.lt_of_not_le h6, h7⟩
    · rw [ite_eq_left (by simpa using h7), ite_eq_right]
      rintro ⟨-, -, -, -, -, -, h⟩
      exact h7 h
  · rw [ite_eq_left (by simpa using h4), ite_eq_right]
    rintro ⟨-, -, -, h, -⟩
    exact h4 h

def admitOf (m : RClientsImplementation.Node)
    (c : Option (Key × Value × ViewProof)) : RClientsImplementation.Node :=
  match c with
  | none => m
  | some (key, val, proof) =>
    { m with
      held := m.held.insert key (val, proof),
      arrivals := m.arrivals ++ [key],
      load := m.load + 1,
      allocation := m.allocation.insert key.1
          (RClientsImplementation.allocation m key.1 + 1) }

theorem admit_fst {Env LazySig : Type}
    (codec : Codec.Bytes RClientsImplementation.Message)
    (m : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig)
    (expected : RClientsAPI.ExpectedQ) (env : Env) :
    (RClientsImplementation.admit_ codec m rt expected env).1 =
      admitOf m (RClientsImplementation.candidate codec m rt.evt
        rt.ctx.incoming rt.ctx.readRequest expected rt.ctx.wellformed) := by
  unfold RClientsImplementation.admit_
  rcases RClientsImplementation.candidate codec m rt.evt rt.ctx.incoming
    rt.ctx.readRequest expected rt.ctx.wellformed with _ | ⟨key, val, proof⟩ <;>
    rfl

theorem candidate_interpret (codec : Codec.Bytes RClientsImplementation.Message)
    (m : RClientsImplementation.Node) (ctx : RClientsAPI.Context) (evt : Event)
    (expected : RClientsAPI.ExpectedQ) :
    interpretNode (admitOf m (RClientsImplementation.candidate codec m evt
        ctx.incoming ctx.readRequest expected ctx.wellformed)) =
      AbstractRClients.admit_ m.params.toPublicParameters (interpretNode m)
        expected ctx.wellformed
        (AbstractRClients.offered (privateCall codec) ctx evt) := by
  unfold RClientsImplementation.candidate
  rw [offered_eq]
  unfold AbstractRClients.admit_
  rcases AbstractRClients.offered (privateCall codec) ctx evt with _ | c
  · simp [AbstractRClients.AdmitOk, admitOf]
  · dsimp only
    rw [admits_eq]
    split_ifs
    · rfl
    · rfl

def stepOf {Env LazySig : Type}
    (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    RClientsImplementation.Node :=
  let s := RClientsImplementation.stepLedger n rt.ctx.wellformed
    (rt.ctx.record ()) (rt.ctx.run ())
  let expected := ExecutionLedger.expected s.1
  let node2 := RClientsImplementation.unflightDecided
    (RClientsImplementation.release n s.2.2) (rt.ctx.decided ())
  let node4 := RClientsImplementation.mark
    (admitOf node2 (RClientsImplementation.candidate codec node2 rt.evt
      rt.ctx.incoming rt.ctx.readRequest expected rt.ctx.wellformed))
    (rt.ctx.proposed ())
  { node4 with ledger := s.1,
               decided := RClientsImplementation.noteDecided node4.decided
                 (rt.ctx.decided ()) s.1.exec,
               castsG := Erased.mk (RClientsImplementation.castsAfter
                 n.params.toPublicParameters n.castsG.out n.ledger s.1
                 (rt.ctx.snapshot ())) }

theorem handleStep_fst {Env LazySig : Type}
    (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    (RClientsImplementation.handleStep codec n rt).1 = stepOf codec n rt := by
  unfold RClientsImplementation.handleStep stepOf
  dsimp only
  rw [← admit_fst codec _ rt _ rt.env]

theorem release_params (n : RClientsImplementation.Node) (keys : List Key) :
    (RClientsImplementation.release n keys).params = n.params := by
  induction keys generalizing n with
  | nil => rw [RClientsImplementation.release]; simp
  | cons k ks ih =>
    rw [RClientsImplementation.release]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    rw [ih]
    unfold RClientsImplementation.releaseKey
    split <;> rfl

theorem unflightDecided_params (n : RClientsImplementation.Node)
    (d : Option (Nat × Option Key)) :
    (RClientsImplementation.unflightDecided n d).params = n.params := by
  rcases d with _ | ⟨_, _ | _⟩ <;> rfl

theorem mark_params (n : RClientsImplementation.Node)
    (p : Option (View × Option Key)) :
    (RClientsImplementation.mark n p).params = n.params := by
  rcases p with _ | ⟨v, _ | key⟩
  · rfl
  · rfl
  · unfold RClientsImplementation.mark
    dsimp only
    split <;> rfl

theorem admitOf_params (m : RClientsImplementation.Node)
    (c : Option (Key × Value × ViewProof)) : (admitOf m c).params = m.params :=
  by rcases c with _ | ⟨k, v, p⟩ <;> rfl

theorem stepOf_params {Env LazySig : Type}
    (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    (stepOf codec n rt).params = n.params := by
  unfold stepOf
  dsimp only
  rw [mark_params, admitOf_params, unflightDecided_params, release_params]

theorem handleHelper_params {Env LazySig : Type}
    (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    (RClientsImplementation.handleHelper codec n rt).1.params = n.params := by
  unfold RClientsImplementation.handleHelper
  split
  · rfl
  · rw [handleStep_fst, stepOf_params]

theorem handleHelper_fst {Env LazySig : Type}
    (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    (RClientsImplementation.handleHelper codec n rt).1 =
      match rt.evt with
      | .timeout _ => n
      | _ => stepOf codec n rt := by
  unfold RClientsImplementation.handleHelper
  split <;> rename_i h
  · rw [h]
  · rw [handleStep_fst]
    split
    · rename_i t h'; exact absurd h' (h t)
    · rfl

theorem interpret_upd (m : RClientsImplementation.Node)
    (L : ExecutionLedger.Ledger) (d : Option (Nat × Option Key))
    (e : SeqNum) (C : Set RClientsAPI.Cast) :
    interpretNode
        { m with
          ledger := L,
          decided := RClientsImplementation.noteDecided m.decided d e,
          castsG := Erased.mk C } =
      { interpretNode m with
        ledger := L,
        decided :=
          RClientsImplementation.noteDecided (interpretNode m).decided d e,
        casts := C } := by
  simp only [interpretNode, Erased.out_mk]

theorem handleHelper_interpret {Nonce Env LazySig : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig)
    (dest : NodeID) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest rt.ctx l)
    (hevt : rt.evt = EnumeratedNetwork.transitionEvent crypto tr.base)
    (hparams : st.extra.params = n.params.toPublicParameters) :
    interpretNode (RClientsImplementation.handleHelper codec n rt).1 =
      AbstractRClients.nextNodeLocal (privateCall codec) crypto st tr
        (interpretNode n) := by
  rw [handleHelper_fst]
  unfold AbstractRClients.nextNodeLocal
  rw [hb]
  rw [hb] at hevt
  cases l with
  | timeout t =>
    simp only [EnumeratedNetwork.transitionEvent] at hevt
    simp only [hevt]
  | interrupt =>
    simp only [EnumeratedNetwork.transitionEvent] at hevt
    simp only [hevt]
    unfold stepOf
    dsimp only
    rw [interpret_upd, mark_interpret, candidate_interpret,
      unflightDecided_interpret, release_interpret, unflightDecided_params,
      release_params, hparams, hevt]
    rfl
  | message created src msg presigs =>
    simp only [EnumeratedNetwork.transitionEvent] at hevt
    simp only [hevt]
    unfold stepOf
    dsimp only
    rw [interpret_upd, mark_interpret, candidate_interpret,
      unflightDecided_interpret, release_interpret, unflightDecided_params,
      release_params, hparams, hevt]
    rfl

theorem interface_reads {LazySig : Type} (st : AbstractRClients.State)
    (id : NodeID) (n : RClientsImplementation.Node)
    (input : NodeRuntime.QueryInput LazySig)
    (hparams : st.extra.params = n.params.toPublicParameters)
    (hsz : n.params.size = st.nodes.length) (hid : n.params.id = id) :
    let q := RClientsImplementation.interfaceHelper n input
    let a := interpretNode n
    (∀ v e, q.heldRequest v e = AbstractRClients.firstProposable a v e 0) ∧
    q.proposedIn () = a.proposedIn ∧
    (∀ p, q.requestValue p = RClientsImplementation.valueOfRequest p) ∧
    AbstractRClients.LedgerQueryValid st.extra.params.issuers q a.ledger ∧
    q.self () = id ∧
    (∀ v, q.holds v = (AbstractRClients.firstProposable a v
      (ExecutionLedger.expected a.ledger) 0).isSome) ∧
    (∀ v, q.leads v =
      decide (AbstractRClients.leaderOf st.extra.params st.nodes.length v =
        id)) := by
  refine ⟨?_, rfl, fun _ => rfl, ?_, hid, ?_, ?_⟩
  · intro v e
    exact firstProposable_interpret n v e 0
  · rw [hparams]
    unfold AbstractRClients.LedgerQueryValid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl
  · intro v
    simp only [RClientsImplementation.interfaceHelper,
      RClientsImplementation.holds, RClientsImplementation.heldRequest]
    rw [firstProposable_interpret]
    rfl
  · intro v
    simp only [RClientsImplementation.interfaceHelper,
      RClientsImplementation.leads, RClientsImplementation.leaderOf,
      AbstractRClients.leaderOf, hparams, ← hsz, hid]
    rcases h : decide (ProtocolDefinitions.leader
      n.params.toPublicParameters.leader0 n.params.size v = id) <;>
      simp_all

end RClientsRemoveNetwork
