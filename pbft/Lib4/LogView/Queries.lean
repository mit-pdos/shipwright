import Lib4.LogView.Defs
import Framework.Link.AbstractProof

open ProtocolDefinitions (View)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogViewRestriction

theorem p_cert_eqv_sym (a : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (b : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (h1 : AbstractLogView.CheckPrepareCertificateEquivalence a b) :
    AbstractLogView.CheckPrepareCertificateEquivalence b a := by
  intro pcert
  exact (h1 pcert).symm

theorem p_cert_eqv_refl (a : ViewChangeVoteAPI.CheckPrepareCertificateQ) :
    AbstractLogView.CheckPrepareCertificateEquivalence a a := by
  intro pcert
  rfl

theorem p_cert_eqv_trans (a : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (b : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (c : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (h1 : AbstractLogView.CheckPrepareCertificateEquivalence a b)
    (h2 : AbstractLogView.CheckPrepareCertificateEquivalence b c) :
    AbstractLogView.CheckPrepareCertificateEquivalence a c := by
  intro pcert
  exact (h1 pcert).trans (h2 pcert)

theorem v_proof_eqv_sym (a : LogViewAPI.CheckViewProofQ)
    (b : LogViewAPI.CheckViewProofQ)
    (h1 : AbstractLogView.CheckViewProofEquivalence a b) :
    AbstractLogView.CheckViewProofEquivalence b a := by
  intro pf
  exact (h1 pf).symm

theorem v_proof_eqv_refl (a : LogViewAPI.CheckViewProofQ) :
    AbstractLogView.CheckViewProofEquivalence a a := by
  intro pf
  rfl

theorem unseal_eqv_sym (a : PreprepareAPI.UnsealQ) (b : PreprepareAPI.UnsealQ)
    (h1 : AbstractLogView.UnsealEquivalent a b) :
    AbstractLogView.UnsealEquivalent b a := by
  intro pf
  exact (h1 pf).symm

theorem unseal_eqv_refl (a : PreprepareAPI.UnsealQ) :
    AbstractLogView.UnsealEquivalent a a := by
  intro pf
  rfl

theorem queryEquivalence_relation :
    Equivalence_.Relation AbstractLogView.QueryEquivalence := by
  have hsym : ∀ x y, AbstractLogView.QueryEquivalence x y →
      AbstractLogView.QueryEquivalence y x := by
    intro x y ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, h2.symm, h3.symm, p_cert_eqv_sym _ _ h4, ?_, ?_⟩
    · intro c c' hc
      exact (h1 c' c (unseal_eqv_sym _ _ hc)).symm
    · intro cc cc' vc vc' ⟨hcc, hvc⟩
      exact (h5 cc' cc vc' vc
          ⟨p_cert_eqv_sym _ _ hcc, v_proof_eqv_sym _ _ hvc⟩).symm
    · intro cc cc' hcc pf
      exact (h6 cc' cc (p_cert_eqv_sym _ _ hcc) pf).symm
  refine ⟨fun x y => ⟨hsym x y, hsym y x⟩, ?_⟩
  intro x y z ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5, b6⟩⟩
  refine ⟨?_, a2.trans b2, a3.trans b3, p_cert_eqv_trans _ _ _ a4 b4, ?_, ?_⟩
  · intro c c' hc
    exact (a1 c c (unseal_eqv_refl c)).trans (b1 c c' hc)
  · intro cc cc' vc vc' ⟨hcc, hvc⟩
    exact (a5 cc cc vc vc ⟨p_cert_eqv_refl cc, v_proof_eqv_refl vc⟩).trans
        (b5 cc cc' vc vc' ⟨hcc, hvc⟩)
  · intro cc cc' hcc pf
    exact (a6 cc cc (p_cert_eqv_refl cc) pf).trans (b6 cc cc' hcc pf)

theorem queryEquivalence_eq (qy qy' : LogViewAPI.Query)
    (h : AbstractLogView.QueryEquivalence qy qy') : qy = qy' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases qy with
  | mk a1 a2 a3 a4 a5 a6 =>
  cases qy' with
  | mk b1 b2 b3 b4 b5 b6 =>
  simp only at h1 h2 h3 h4 h5 h6
  have e1 : a1 = b1 := funext fun u => h1 u u (unseal_eqv_refl u)
  have e2 : a2 = b2 := funext fun () => h2
  have e3 : a3 = b3 := funext fun () => h3
  have e4 : a4 = b4 := funext fun c => RuntimeLibrary.FutureOption.ext (funext fun () => h4 c)
  have e5 : a5 = b5 := funext fun cc => funext fun vc =>
    RuntimeLibrary.FutureOption.ext <| funext fun () =>
    h5 cc cc vc vc ⟨p_cert_eqv_refl cc, v_proof_eqv_refl vc⟩
  have e6 : a6 = b6 := funext fun cc => funext fun pf =>
    RuntimeLibrary.FutureOption.ext <| funext fun () =>
    h6 cc cc (p_cert_eqv_refl cc) pf
  subst e1 e2 e3 e4 e5 e6
  rfl

theorem traversal_queryValidCompatible {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) :
    ProofBuilder.QueryValidCompatible AbstractLogView.QueryEquivalence
      (AbstractLogView.QueryValid (Private := Private P1 P2)
        (Message := Message M1 M2)
        (interpretPrivateCall pcall0 codec) codec) := by
  intro st id evt qy qy' h
  rw [queryEquivalence_eq qy qy' h]

theorem el_queryEquivalence_eq (qy qy' : EphemeralLogAPI.Query)
    (h : AbstractEphemeralLog.QueryEquivalence qy qy') : qy = qy' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases qy with
  | mk a1 a2 a3 a4 a5 =>
  cases qy' with
  | mk b1 b2 b3 b4 b5 =>
  simp only at h1 h2 h3 h4 h5
  have e1 : a1 = b1 := funext fun () => h1
  have e2 : a2 = b2 := funext fun () => h2
  have e3 : a3 = b3 := funext fun c => RuntimeLibrary.FutureOption.ext <| funext fun () => h3 c
  have e4 : a4 = b4 := funext fun u => h4 u u (fun _ => rfl)
  have e5 : a5 = b5 :=
      funext fun u => funext fun ok => h5 u u ok ok ⟨fun _ => rfl, rfl⟩
  subst e1 e2 e3 e4 e5
  rfl

theorem vc_queryEquivalence_eq (qy qy' : ViewChangeVoteAPI.Query)
    (h : AbstractViewChangeVote.QueryEquivalence qy qy') : qy = qy' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases qy with
  | mk a1 a2 a3 a4 a5 a6 a7 =>
  cases qy' with
  | mk b1 b2 b3 b4 b5 b6 b7 =>
  simp only at h1 h2 h3 h4 h5 h6 h7
  have e1 : a1 = b1 := funext fun () => h1
  have e2 : a2 = b2 := funext fun () => h3
  have e3 : a3 = b3 := Runtime.Future.ext (funext fun () => h2)
  have e4 : a4 = b4 := funext fun () => h6
  have e5 : a5 = b5 := funext fun cc => funext fun vc =>
    RuntimeLibrary.FutureOption.ext <| funext fun () =>
    h5 cc cc vc vc ⟨fun _ => rfl, fun _ => rfl⟩
  have e6 : a6 = b6 := funext fun cc => funext fun pf =>
    RuntimeLibrary.FutureOption.ext <| funext fun () =>
    h7 cc cc (fun _ => rfl) pf
  have e7 : a7 = b7 := funext fun cc => funext fun vc =>
    RuntimeLibrary.FutureOption.ext <| funext fun () =>
    h4 cc cc vc vc ⟨fun _ => rfl, fun _ => rfl⟩
  subst e1 e2 e3 e4 e5 e6 e7
  rfl

theorem join_queryEquivalence_eq (qy qy' : LogViewImplementation.Query2)
    (h : AbstractProtocol2ViewChange.Equivalence
      AbstractEphemeralLog.QueryEquivalence
      AbstractViewChangeVote.QueryEquivalence qy qy') : qy = qy' := by
  obtain ⟨h1, h2⟩ := h
  have e1 := el_queryEquivalence_eq _ _ h1
  have e2 := vc_queryEquivalence_eq _ _ h2
  cases qy
  cases qy'
  simp only at e1 e2
  subst e1 e2
  rfl

theorem query_eqv_refl (qy : LogViewAPI.Query) :
    AbstractLogView.QueryEquivalence qy qy := by
  refine ⟨?_, rfl, rfl, p_cert_eqv_refl _, ?_, ?_⟩
  · intro c c' hc
    have e : c = c' := funext fun p => RuntimeLibrary.FutureOption.ext (funext fun () => hc p)
    rw [e]
  · intro cc cc' vc vc' ⟨hcc, hvc⟩
    have e1 : cc = cc' := funext fun p => RuntimeLibrary.FutureOption.ext (funext fun () => hcc p)
    have e2 : vc = vc' := funext fun p => Runtime.Future.ext (funext fun () => hvc p)
    rw [e1, e2]
  · intro cc cc' hcc pf
    have e1 : cc = cc' := funext fun p => RuntimeLibrary.FutureOption.ext (funext fun () => hcc p)
    rw [e1]
    rfl

theorem join_context_eqv_refl (ctx : LogViewImplementation.Context2) :
    AbstractProtocol2ViewChange.Equivalence
      (fun c c' : EphemeralLogAPI.Context => c = c')
      (fun c c' : ViewChangeVoteAPI.Context => c = c') ctx ctx :=
  ⟨rfl, rfl⟩

theorem traversal_queryEquivalencePreserved {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (cparams : List (Option LogViewImplementation.Parameters2))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (JoinToView.U2 M1 M2)) :
    ProofBuilder.QueryEquivalencePreserved codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Eqvqy AbstractLogView.QueryEquivalence
      LogViewImplementation.interface := by
  intro evt qy qy' h
  have e := join_queryEquivalence_eq qy qy' h
  subst e
  exact query_eqv_refl _

theorem traversal_queryContextCompatible {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (cparams : List (Option LogViewImplementation.Parameters2))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (JoinToView.U2 M1 M2)) :
    ProofBuilder.QueryContextCompatible codec LogViewImplementation.context
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).Eqvqy
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).Eqvctx := by
  intro evt ctx qy qy' h
  have e := join_queryEquivalence_eq qy qy' h
  subst e
  exact join_context_eqv_refl _

theorem traversal_contextEquivalencePreserved {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (cparams : List (Option LogViewImplementation.Parameters2))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (JoinToView.U2 M1 M2)) :
    ProofBuilder.ContextEquivalencePreserved codec LogViewImplementation.context
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).Eqvqy
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).Eqvctx
      Eq := by
  intro evt qy ctx ctx' h
  obtain ⟨-, h⟩ := h
  subst h
  exact join_context_eqv_refl _

theorem nodes1_getElem (nodes : List (Option Node)) (i : Nat)
    (h : i < (AbstractProtocol2ViewChange.nodes1 nodes).length) :
    (AbstractProtocol2ViewChange.nodes1 nodes)[i] =
      Option.map (fun n => n.first)
        (nodes[i]'(by simpa [AbstractProtocol2ViewChange.nodes1] using h)) := by
  simp only [AbstractProtocol2ViewChange.nodes1, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
  split <;> simp_all

theorem nodes2_getElem (nodes : List (Option Node)) (i : Nat)
    (h : i < (AbstractProtocol2ViewChange.nodes2 nodes).length) :
    (AbstractProtocol2ViewChange.nodes2 nodes)[i] =
      Option.map (fun n => n.second)
        (nodes[i]'(by simpa [AbstractProtocol2ViewChange.nodes2] using h)) := by
  simp only [AbstractProtocol2ViewChange.nodes2, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
  split <;> simp_all

theorem nodes1_getElem! (nodes : List (Option Node)) (i : Nat) :
    (AbstractProtocol2ViewChange.nodes1 nodes)[i]! =
      Option.map (fun n => n.first) nodes[i]! := by
  have hl := AbstractProtocol2ViewChange.nodes1_spec nodes
  by_cases h : i < nodes.length
  · rw [getElem!_pos nodes i h, getElem!_pos _ i (by omega), nodes1_getElem]
  · rw [getElem!_neg nodes i h, getElem!_neg _ i (by omega)]; rfl

theorem nodes2_getElem! (nodes : List (Option Node)) (i : Nat) :
    (AbstractProtocol2ViewChange.nodes2 nodes)[i]! =
      Option.map (fun n => n.second) nodes[i]! := by
  have hl := AbstractProtocol2ViewChange.nodes2_spec nodes
  by_cases h : i < nodes.length
  · rw [getElem!_pos nodes i h, getElem!_pos _ i (by omega), nodes2_getElem]
  · rw [getElem!_neg nodes i h, getElem!_neg _ i (by omega)]; rfl

theorem seqHonest_getElem! {T : Type} (nodes : List (Option T)) (i : Nat) :
    (AbstractLogView.seqHonest nodes)[i]! = nodes[i]!.isSome := by
  by_cases h : i < nodes.length
  · rw [getElem!_pos nodes i h, getElem!_pos _ i
        (by simpa [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes] using h)]
    simp [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes]
  · rw [getElem!_neg nodes i h, getElem!_neg _ i
        (by simpa [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes] using h)]
    rfl

theorem seqHonest_nodes2 (nodes : List (Option Node)) :
    AbstractLogView.seqHonest nodes = AbstractViewChangeVote.seqHonest
        (AbstractProtocol2ViewChange.nodes2 nodes) := by
  have hl := AbstractProtocol2ViewChange.nodes2_spec nodes
  apply List.ext_getElem
  · simp [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes,
        AbstractViewChangeVote.seqHonest, hl,
        -AbstractProtocol2Sum.nodes1_length,
        -AbstractProtocol2Sum.nodes2_length]
  · intro i h1 h2
    simp only [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes,
      AbstractViewChangeVote.seqHonest, List.getElem_map]
    rw [nodes2_getElem]; simp

theorem semiInterpretNodes_getElem! {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) (i : Nat) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]! =
      Option.map interpretNodeHelper st.nodes[i]! := by
  have hl := ProofBuilder.semiInterpretNodes_spec interpretNode codec st
  by_cases h : i < st.nodes.length
  · rw [getElem!_pos st.nodes i h, getElem!_pos _ i (by omega)]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    split <;> simp_all [interpretNode]
  · rw [getElem!_neg st.nodes i h, getElem!_neg _ i (by omega)]; rfl

theorem seqHonest_semiInterpretNodes {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) :
    AbstractLogView.seqHonest
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      AbstractLogView.seqHonest st.nodes := by
  apply List.ext_getElem
  · simp [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes,
        ProofBuilder.semiInterpretNodes]
  · intro i h1 h2
    rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, seqHonest_getElem!,
      seqHonest_getElem!, semiInterpretNodes_getElem!, Option.isSome_map]

theorem cp0_getElem (aparams : List (Option LogViewAPI.Parameters)) (i : Nat)
    (h : i < (JoinNetwork2.computeParams0
      (ProofBuilder.mapParams LogViewImplementation.pp aparams)).length) :
    (JoinNetwork2.computeParams0
      (ProofBuilder.mapParams LogViewImplementation.pp aparams))[i] =
      Option.map (fun p => (LogViewImplementation.pp p).1)
        (aparams[i]'(by simpa
                         [JoinNetwork2.computeParams0, ProofBuilder.mapParams]
                         using h)) := by
  simp only [JoinNetwork2.computeParams0, ProofBuilder.mapParams,
    Dafny.Seq.getElem_gen, Fin.getElem_fin]
  split <;> rename_i x hx <;> split at hx <;> simp_all

theorem cp1_getElem (aparams : List (Option LogViewAPI.Parameters)) (i : Nat)
    (h : i < (JoinNetwork2.computeParams1
      (ProofBuilder.mapParams LogViewImplementation.pp aparams)).length) :
    (JoinNetwork2.computeParams1
      (ProofBuilder.mapParams LogViewImplementation.pp aparams))[i] =
      Option.map (fun p => (LogViewImplementation.pp p).2)
        (aparams[i]'(by simpa
                         [JoinNetwork2.computeParams1, ProofBuilder.mapParams]
                         using h)) := by
  simp only [JoinNetwork2.computeParams1, ProofBuilder.mapParams,
    Dafny.Seq.getElem_gen, Fin.getElem_fin]
  split <;> rename_i x hx <;> split at hx <;> simp_all

theorem cp0_eq (aparams : List (Option LogViewAPI.Parameters)) :
    JoinNetwork2.computeParams0
      (ProofBuilder.mapParams LogViewImplementation.pp aparams) =
      aparams.map (Option.map fun p => (LogViewImplementation.pp p).1) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams0, ProofBuilder.mapParams]
  · intro i h1 h2
    rw [cp0_getElem aparams i h1]
    simp only [List.getElem_map]

theorem cp1_eq (aparams : List (Option LogViewAPI.Parameters)) :
    JoinNetwork2.computeParams1
      (ProofBuilder.mapParams LogViewImplementation.pp aparams) =
      aparams.map (Option.map fun p => (LogViewImplementation.pp p).2) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams1, ProofBuilder.mapParams]
  · intro i h1 h2
    rw [cp1_getElem aparams i h1]
    simp only [List.getElem_map]

theorem vc_pin_at (aparams : List (Option LogViewAPI.Parameters))
    (pub : ViewChangeVoteAPI.PublicParameters)
    (hpin : ProofBuilder.Params.PublicAt
      (fun p : ViewChangeVoteAPI.Parameters => p.toPublicParameters) pub
      (JoinNetwork2.computeParams1
          (ProofBuilder.mapParams LogViewImplementation.pp aparams)))
    (i : Nat) (p : LogViewAPI.Parameters) (hp : aparams[i]! = some p) :
    p.duration0 = pub.duration0 ∧ p.view = pub.view := by
  rw [cp1_eq] at hpin
  have h := hpin i _ (honestNode_map.2 ⟨p, honestNode_iff_getElem!.2 hp, rfl⟩)
  exact ⟨congrArg ViewChangeVoteAPI.PublicParameters.duration0 h,
    congrArg ViewChangeVoteAPI.PublicParameters.view h⟩

theorem el_pin_at (aparams : List (Option LogViewAPI.Parameters))
    (pub : EphemeralBroadcastAPI.PublicParameters)
    (hpin : ProofBuilder.Params.PublicAt
      (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters) pub
      (JoinNetwork2.computeParams0
          (ProofBuilder.mapParams LogViewImplementation.pp aparams)))
    (i : Nat) (p : LogViewAPI.Parameters) (hp : aparams[i]! = some p) :
    p.leader0 = pub.leader0 ∧ p.view = pub.view := by
  rw [cp0_eq] at hpin
  have h := hpin i _ (honestNode_map.2 ⟨p, honestNode_iff_getElem!.2 hp, rfl⟩)
  exact ⟨congrArg EphemeralBroadcastAPI.PublicParameters.leader0 h,
    congrArg EphemeralBroadcastAPI.PublicParameters.view h⟩

theorem init_facts {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (aparams : List (Option LogViewAPI.Parameters))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (hpat : EnumeratedNetwork.honestNodes st.nodes = EnumeratedNetwork.honestNodes aparams) (h1 :
      let cparams := ProofBuilder.mapParams LogViewImplementation.pp aparams
      ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).Init pcall0 cparams) st) :
    let cparams := ProofBuilder.mapParams LogViewImplementation.pp aparams
    AbstractEphemeralLog.Init (AbstractProtocol2ViewChange.state1 st) ∧
    AbstractViewChangeVote.Init pcall0.second
      (AbstractProtocol2ViewChange.state2 st) ∧
    ProofBuilder.Params.PublicAt
      (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters)
      st.extra.first.params.toPublicParameters
        (JoinNetwork2.computeParams0 cparams) ∧
    ProofBuilder.Params.PublicAt
      (fun p : ViewChangeVoteAPI.Parameters => p.toPublicParameters)
      st.extra.second.params (JoinNetwork2.computeParams1 cparams) ∧
    (∀ (id : Nat) (n : Node), st.nodes[id]! = some n →
      n.first.vproof = none ∧ n.first.pcert = none ∧ n.first.ccert = none ∧
        n.first.vcommit = none ∧ n.first.ventry = none ∧
      n.second.recv = false ∧ n.second.send = none ∧ n.second.vproof = none ∧
        n.second.start = 0 ∧
      n.second.time = 0) ∧
    (∃ id0, id0 < st.nodes.length ∧ st.nodes[id0]!.isSome = true) ∧
    aparams.length = st.nodes.length ∧
    st.extra.first.params.view = st.extra.second.params.view := by
  intro cparams
  have hl1 := AbstractProtocol2ViewChange.nodes1_spec st.nodes
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec st.nodes
  have hinit := h1
  simp only [cVertex, AbstractProtocol2ViewChange.spec,
    AbstractProtocol2ViewChange.And,
    AbstractEphemeralLog.spec, AbstractViewChangeVote.spec] at hinit
  obtain ⟨⟨hEpin, hEL⟩, ⟨hVpin, hVC⟩⟩ := hinit
  change ProofBuilder.Params.PublicAt
    (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters)
    st.extra.first.params.toPublicParameters
    (JoinNetwork2.computeParams0
        (ProofBuilder.mapParams LogViewImplementation.pp aparams))
    at hEpin
  change ProofBuilder.Params.PublicAt
    (fun p : ViewChangeVoteAPI.Parameters => p.toPublicParameters)
      st.extra.second.params
    (JoinNetwork2.computeParams1
        (ProofBuilder.mapParams LogViewImplementation.pp aparams))
    at hVpin
  refine ⟨hEL, hVC, hEpin, hVpin, ?_⟩
  obtain ⟨hEN, -⟩ := hEL
  obtain ⟨hVN, hVex, -⟩ := hVC
  simp only [AbstractProtocol2ViewChange.state1,
             AbstractProtocol2ViewChange.state2] at hEN hVN hVex
  have hnode : ∀ (id : Nat) (n : Node), st.nodes[id]! = some n →
      n.first.vproof = none ∧ n.first.pcert = none ∧ n.first.ccert = none ∧
        n.first.vcommit = none ∧ n.first.ventry = none ∧
      n.second.recv = false ∧ n.second.send = none ∧ n.second.vproof = none ∧
        n.second.start = 0 ∧
      n.second.time = 0 := by
    intro id n hn
    have hlt : id < st.nodes.length := by
      by_contra h; rw [getElem!_neg st.nodes id h] at hn; cases hn
    have e1 := (AbstractEphemeralLog.initNodes_iff _).1 hEN id
        ⟨by omega, by rw [nodes1_getElem!, hn]; rfl⟩
    have e2 := (AbstractViewChangeVote.initNodes_iff _).1 hVN id
        ⟨by omega, by rw [nodes2_getElem!, hn]; rfl⟩
    rw [nodes1_getElem!, hn] at e1
    rw [nodes2_getElem!, hn] at e2
    simp only [Option.map_some, Option.get!_some, Option.isNone_iff_eq_none]
        at e1 e2
    simp only [Bool.not_eq_true] at e2
    exact ⟨e1.1, e1.2.1, e1.2.2.1, e1.2.2.2.1, e1.2.2.2.2, e2.1, e2.2.1,
        e2.2.2.1, e2.2.2.2.1, e2.2.2.2.2⟩
  obtain ⟨id0, hid0, hs0⟩ := (AbstractViewChangeVote.existsHonest_iff _).1 hVex
  rw [← hl2] at hid0
  rw [nodes2_getElem!, Option.isSome_map] at hs0
  have haplen : aparams.length = st.nodes.length := by
    simpa [EnumeratedNetwork.honestNodes] using (congrArg List.length hpat).symm
  have hE0 : ∀ i : Nat, st.nodes[i]!.isSome = aparams[i]!.isSome := fun i => by
    rw [← seqHonest_getElem! st.nodes i, ← seqHonest_getElem! aparams i]
    exact congrArg (·[i]!) hpat
  have hview : st.extra.first.params.view = st.extra.second.params.view := by
    have hs0' : aparams[id0]!.isSome = true := by rw [← hE0]; exact hs0
    obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.mp hs0'
    exact (el_pin_at aparams _ hEpin id0 p hp').2.symm.trans
        (vc_pin_at aparams _ hVpin id0 p hp').2
  exact ⟨hnode, ⟨id0, hid0, hs0⟩, haplen, hview⟩

theorem state_tick {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option LogViewAPI.Parameters)) (st : State P1 P2)

    (h1 : (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).Tickp st) :

    AbstractLogView.TickOk
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) := by
  have htick := h1
  simp only [cVertex, AbstractProtocol2ViewChange.spec,
    AbstractProtocol2ViewChange.And,
    AbstractEphemeralLog.spec, AbstractViewChangeVote.spec,
      AbstractEphemeralLog.TickOk,
    AbstractEphemeralLog.TickOkHelper, AbstractViewChangeVote.TickOk,
    AbstractViewChangeVote.TickOkHelper, AbstractProtocol2ViewChange.state1,
    AbstractProtocol2ViewChange.state2] at htick
  obtain ⟨hEt, hVd, hVn⟩ := htick
  simp only [AbstractLogView.TickOk, ProofBuilder.semiInterpretStateExtra,
      interpretExtra]
  refine ⟨hVd, hEt, fun hst id => (AbstractLogView.nodeTickOk_iff _ _).2
      fun ⟨hlt, hs⟩ => ?_⟩
  dsimp only at hlt hs ⊢
  rw [ProofBuilder.semiInterpretNodes_spec] at hlt ⊢
  rw [semiInterpretNodes_getElem!, Option.isSome_map] at hs
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec st.nodes
  have hVn' := (AbstractViewChangeVote.nodeTickOk_iff _ _ _ _).1 (hVn hst id)
      ⟨by rw [← hl2]; exact hlt, by rw [nodes2_getElem!, hn]; rfl⟩
  rw [nodes2_getElem!, hn] at hVn'
  rw [semiInterpretNodes_getElem!, hn]
  simp only [Option.map_some, Option.get!_some, interpretNodeHelper] at hVn' ⊢
  refine ⟨hVn', ?_⟩
  rintro ⟨hcom, -, hvp, htime⟩
  rcases of_decide_eq_true hcom with hall | habout
  · intro id'
    rw [AbstractLogView.nodeCommittedAt_iff]
    intro ⟨hlt', hs'⟩
    rw [ProofBuilder.semiInterpretNodes_spec] at hlt'
    rw [semiInterpretNodes_getElem!] at hs' ⊢
    rw [Option.isSome_map] at hs'
    have := hall id' ⟨hlt', hs'⟩
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
    rw [hn'] at this ⊢
    simpa [interpretNodeHelper] using this
  · exfalso
    obtain ⟨-, -, -, hdl, hbefore⟩ := habout
    have hb := hbefore id ⟨hlt, hs, hdl⟩
    simp only [hn, Option.get!_some, hvp, ↓reduceIte] at hb
    have ht := hEt hdl
    rw [htime] at hb
    exact absurd (lt_of_le_of_lt ht hb) (lt_irrefl _)

theorem state_init {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option LogViewAPI.Parameters)) (st : State P1 P2)
    (hpat : EnumeratedNetwork.honestNodes st.nodes = EnumeratedNetwork.honestNodes aparams) (h1 :
      let cparams := ProofBuilder.mapParams LogViewImplementation.pp aparams
      ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).Init pcall0 cparams) st) :

    AbstractLogView.Init (interpretPrivateCall pcall0)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) := by
  obtain ⟨hEL, hVC, hEpin, hVpin, hnode, ⟨id0, hid0, hs0⟩, haplen, hview⟩ :=
    init_facts pcall0 aparams crypto codec st hpat h1
  simp only [AbstractEphemeralLog.Init, AbstractViewChangeVote.Init,
    AbstractProtocol2ViewChange.state1,
      AbstractProtocol2ViewChange.state2] at hEL hVC
  obtain ⟨-, hEsend, hEsentry, hEval, hEps, hEdl⟩ := hEL
  obtain ⟨-, hVex, hVpc, hVps, hVdl, -, hVmono⟩ := hVC
  have hpos : 0 < Partition.count (AbstractLogView.seqHonest st.nodes) := by
    rw [seqHonest_nodes2]
    exact ProofBuilder.Params.existsHonest_iff_count.1 hVex
  have hE0 : ∀ i : Nat, st.nodes[i]!.isSome = aparams[i]!.isSome := fun i => by
    rw [← seqHonest_getElem! st.nodes i, ← seqHonest_getElem! aparams i]
    exact congrArg (·[i]!) hpat
  have hsend : st.extra.first.send = none := Option.isNone_iff_eq_none.mp hEsend
  have hedl : st.extra.first.deadline = none :=
      Option.isNone_iff_eq_none.mp hEdl
  have hnot : ¬ InterpretCommitting st := by
    rintro (h | h)
    · have := h id0 ⟨hid0, hs0⟩
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs0
      rw [hn] at this
      simp [(hnode id0 n hn).2.2.1] at this
    · simp [AboutToCommit, hsend] at h
  simp only [AbstractLogView.Init, ProofBuilder.semiInterpretStateExtra,
    interpretExtra,
    seqHonest_semiInterpretNodes]
  refine ⟨?_, ?_, hpos, hEsend, hEsentry, ?_, hEval, ?_, hEps, hVps, hVdl, hEdl⟩
  · intro acodec epcertx epcertx' priv vproof hmono
    exact hVmono (AbstractProtocol2ViewChange.codec2 acodec) epcertx epcertx'
      priv.extra.second.priv vproof hmono
  · rw [AbstractLogView.initNodes_iff]
    intro id ⟨hlt, hs⟩
    rw [semiInterpretNodes_getElem!] at hs ⊢
    rw [Option.isSome_map] at hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hnode id n hn
    simp [hn, interpretNodeHelper, AbstractLogView.initNode, a1, a2, a3, a4, a5,
        a6, a7, a8, a9, a10]
  · simp [pcertsOf, hVpc]
  · simpa using hnot

theorem state_init_params {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option LogViewAPI.Parameters)) (st : State P1 P2)
    (hpat : EnumeratedNetwork.honestNodes st.nodes = EnumeratedNetwork.honestNodes aparams) (h1 :
      let cparams := ProofBuilder.mapParams LogViewImplementation.pp aparams
      ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).Init pcall0 cparams) st) :

    InvarAt st := by
  obtain ⟨hEL, hVC, -, -, hnode, -, -, hview⟩ :=
      init_facts pcall0 aparams crypto codec st hpat h1
  simp only [AbstractEphemeralLog.Init, AbstractViewChangeVote.Init,
    AbstractProtocol2ViewChange.state1,
      AbstractProtocol2ViewChange.state2] at hEL hVC
  obtain ⟨-, hEsend, hEsentry, -⟩ := hEL
  obtain ⟨-, -, -, -, hVdl, -⟩ := hVC
  have hsend : st.extra.first.send = none := Option.isNone_iff_eq_none.mp hEsend
  have hsentry : st.extra.first.sentry = none :=
      Option.isNone_iff_eq_none.mp hEsentry
  have hvdl : st.extra.second.deadline = none :=
      Option.isNone_iff_eq_none.mp hVdl
  refine ⟨hview, by simp [SentryIsSend, hsend, hsentry], ?_, ?_, ?_⟩
  · intro _ id ⟨_, hs⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    simp [hn, (hnode id n hn).2.2.2.2.2.2.1]
  · intro h
    simp [hsend] at h
  · exact ⟨fun h => by simp [hvdl] at h, fun _ => by simp [hvdl]⟩

theorem state_init_deadline {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option LogViewAPI.Parameters)) (st : State P1 P2)
    (hpat : EnumeratedNetwork.honestNodes st.nodes = EnumeratedNetwork.honestNodes aparams) (h1 :
      let cparams := ProofBuilder.mapParams LogViewImplementation.pp aparams
      ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).Init pcall0 cparams) st) :
    InterpretContextOkDeadline st := by
  obtain ⟨hEL, -⟩ := init_facts pcall0 aparams crypto codec st hpat h1
  simp only [AbstractEphemeralLog.Init, AbstractProtocol2ViewChange.state1]
    at hEL
  obtain ⟨-, -, -, -, -, hEdl⟩ := hEL
  have hedl : st.extra.first.deadline = none :=
      Option.isNone_iff_eq_none.mp hEdl
  intro h
  simp [hedl] at h

theorem traversal_state {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option LogViewAPI.Parameters)) :
    let cparams := ProofBuilder.mapParams LogViewImplementation.pp aparams
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsState crypto
      codec interpretExtra
      interpretNode (Invar pcall0)
        (ProofBuilder.InitAt cparams (vx.Init pcall0 cparams))
      (ProofBuilder.PublicInit (S := AbstractLogView.sig
          (Codec.Bytes (JoinToView.U2 M1 M2) → AbstractLogView.PrivateCall
            (Private P1 P2)) (Private P1 P2) (JoinToView.U2 M1 M2))
        aparams (AbstractLogView.Init (interpretPrivateCall pcall0)))
      vx.Tickp AbstractLogView.TickOk := by
  intro cparams vx st
  refine ⟨fun hinit => ?_, fun ⟨_, htick⟩ => state_tick pcall0 crypto codec
      aparams st htick⟩
  obtain ⟨hpat0, -, hinit⟩ := hinit
  have hpat : EnumeratedNetwork.honestNodes st.nodes = EnumeratedNetwork.honestNodes aparams :=
    hpat0.trans (ProofBuilder.honestNodes_mapParams _ _)
  obtain ⟨-, -, hEpin, hVpin, -⟩ :=
      init_facts pcall0 aparams crypto codec st hpat hinit
  refine ⟨⟨state_init_params pcall0 crypto codec aparams st hpat hinit,
    state_init_deadline pcall0 crypto codec aparams st hpat hinit⟩, ?_,
    state_init pcall0 crypto codec aparams st hpat hinit⟩
  intro i p hp
  have hp' := honestNode_iff_getElem!.1 hp
  have hv1 := el_pin_at aparams _ hEpin i p hp'
  have hv2 := vc_pin_at aparams _ hVpin i p hp'
  exact LogViewAPI.PublicParameters.ext hv1.1 hv2.1 hv2.2

end LogViewRestriction
