import ABC.AC.Leaf.Refinement

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.ACRemoveNetwork

theorem interpretTransition_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (params : List (Option ACAPI.Parameters))
    (st : Network.State Node) (dest : NodeID) (ctx : ACAPI.Context)
    (l : Network.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes dest n) :
    interpretTransition crypto codec params st (.local_ dest ctx l) =
      label (after crypto codec st dest ctx l n) := by
  unfold interpretTransition
  unfold HonestNode at hn
  simp only [hn]

theorem stepOf_local {Nonce : Type} (dest : NodeID) (ctx : ACAPI.Context)
    (l : Network.LocalTransition Nonce) (a : AbstractAC.ExtraTransition) :
    AbstractAC.stepOf ({ base := .local_ dest ctx l, abs := a } :
      AbstractAC.Transition Nonce) =
      some
        { dest := dest, offer := ctx.submit (), message := msgOf l,
          label := a } := by
  cases l <;> rfl

theorem stepNode_other (t : Nat) (nodes : AbstractAC.Nodes)
    (s : AbstractAC.Step) (k : NodeID) (hk : s.dest ≠ k) (a : AbstractAC.Node) :
    AbstractAC.stepNode t nodes (some s) k a = a := by
  simp [AbstractAC.stepNode, hk]

theorem nextNodes {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (tr : Network.Transition ACAPI.Context Nonce)
    (hI : Invar crypto addr codec params st) : (interp codec params
      (Network.nextState crypto addr (handler codec) st tr)).nodes =
      AbstractAC.stepNodes crypto.threshold (interp codec params st).nodes
        (AbstractAC.stepOf
          ({ base := tr,
             abs := interpretTransition crypto codec params st tr } :
            AbstractAC.Transition Nonce)) := by
  rw [interp_nodes, interp_nodes]
  by_cases hc : ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n
  · obtain ⟨dest, ctx, l, n, rfl, hn⟩ := hc
    have hab := step_abstract crypto hinv params st hI dest ctx l n hn
    rw [interpretTransition_ok crypto codec params st dest ctx l n hn,
      stepOf_local]
    rw [ABCLemmas.nextState_ok crypto addr (handler codec) st dest ctx l n hn]
    apply List.ext_getElem?
    intro k
    rw [AbstractAC.stepNodes_getElem?]
    simp only [List.getElem?_map, List.getElem?_set]
    by_cases hk : dest = k
    · subst hk
      have := hn
      unfold HonestNode at this
      simp only [hn.lt, ↓reduceIte, this, Option.map_some]
      rw [AbstractAC.stepNode, ite_eq_left rfl, hab]
    · simp only [hk, ↓reduceIte]
      cases st.nodes[k]? with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some m =>
          simp only [Option.map_some]
          rw [stepNode_other _ _ _ _ hk]
  · obtain ⟨h1, -, -⟩ :=
      ABCLemmas.nextState_frame crypto addr (handler codec) st tr
      (ABCLemmas.not_ok_cases st tr hc)
    rw [h1]
    rcases tr with g | ⟨dest, ctx, l⟩
    · cases g
      exact (AbstractAC.stepNodes_none _ _).symm
    · rw [stepOf_local]
      apply List.ext_getElem?
      intro k
      rw [AbstractAC.stepNodes_getElem?]
      simp only [List.getElem?_map]
      cases hk : st.nodes[k]? with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some m =>
          simp only [Option.map_some]
          rw [stepNode_other]
          rintro rfl
          exact hc ⟨_, ctx, l, m, rfl, hk⟩

theorem queryValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st) (id : NodeID)
    (evt : Event) (n : Node) (hn : st.nodes[id]! = some n)
    (input : Async.ProgramQuery.Input LazySignature) (hv : input.sys.verify =
      Network.verifyKey crypto (Network.honestNodes st.nodes) st.sched.signed) :
    AbstractAC.QueryValid (interp codec params st) id evt
      (ACImplementation.interface codec n input) := by
  have hn' : HonestNode st.nodes id n := honestNode_iff_getElem!.2 hn
  obtain ⟨hd, hsize, -⟩ := hI.params_eq id n hn'
  have hle := size_le_hon hI hn'
  have hvf : n.params.dir.verifier input.sys.verify =
      EnumeratedNetwork.nodeVerify crypto.toCryptosystem
        (Network.honestNodes st.nodes) st.sched.signed := by
    rw [hv]
    exact EnumeratedNetwork.verifier_verifyKey crypto.toCryptosystem _ _ _
      hd.symm (by
        show n.params.size = _
        rw [hsize, ← hI.length]; simp [Network.honestNodes])
  have hcc : ∀ j pf, ACImplementation.checkCulprit codec
      (n.params.dir.verifier input.sys.verify) n.params.size j pf =
      ACImplementation.checkCulprit codec
        (Network.verify crypto (Network.honestNodes st.nodes) st.sched.signed)
        n.params.size j pf := fun j pf => by
    rw [hvf]; exact checkCulprit_node crypto _ _ codec _ j pf hle
  unfold AbstractAC.QueryValid
  rw [interp_nodes, ifHonest_of_honestNode (honestNode_map.2 ⟨n, hn', rfl⟩)]
  simp only [ACImplementation.interface, ACImplementation.interfaceHelper,
    Async.ProgramQuery.Input.atNodes, Async.ProgramQuery.Cryptography.atNodes,
    hcc]
  simp only [hsize]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro F hF
    exact detOk_detectable st.nodes F ((hI.nodes id n hn').detected_ok F hF)
  · intro k nk F hk hF
    obtain ⟨m, hm, rfl⟩ := honestNode_map.1 hk
    exact (hI.nodes k m hm).detected_check F hF
  · intro j pf h
    unfold ACImplementation.checkCulprit at h
    split at h
    · rename_i p _
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨hlt, hne⟩, h1⟩, h2⟩ := h
      rw [← hI.length] at hlt
      simp only [AbstractAC.dishonest, Finset.mem_filter, Finset.mem_range,
        List.length_map, List.getElem?_map]
      rcases hon_cases hlt with ⟨nj, hj⟩ | hnone
      · exact absurd (honest_one_value crypto hinv hI hj h1 h2) hne
      · exact ⟨hlt, by rw [hnone]; rfl⟩
    · cases h

theorem init_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option ACAPI.Parameters))
    (hP : ACAPI.implParamsOkAt (crypto.directory addr) params)
    (st : Network.State Node)
    (hinit : Network.Init ACImplementation.init params st) :
    Invar crypto addr codec params st ∧
      ProofBuilder.PublicInit (S := AbstractAC.sig AbstractAC.PrivateCall
        Message) params AbstractAC.Init (interp codec params st) := by
  refine ⟨invar_init crypto codec params hP st hinit, fun _ _ _ => rfl, ?_⟩
  intro id node hnode
  rw [interp_nodes, honestNode_map] at hnode
  obtain ⟨n, hn, rfl⟩ := hnode
  obtain ⟨p, -, rfl⟩ := init_honest params st hinit id n hn
  rfl

end Async.ACRemoveNetwork
