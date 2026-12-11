import Lib4H.Chain.JoinStep
import Lib4H.Chain.RefParams

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

theorem joinNode_pcertSend {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (w : View) (c : ValueCertificate × ViewValue) :
    let n' := ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n
    (viewNode n' w).pcert = some c →
      (viewNode n w).pcert = some c ∨
      ∃ e, st.extra w = some e ∧ e.send.map Prod.fst = some c.2 := by
  intro n' hl
  simp only [viewNode] at hl ⊢
  cases hx' : n' w with
  | none => rw [hx'] at hl; simp [AbstractHotStuffView.initNode] at hl
  | some x' =>
    rw [hx'] at hl
    obtain ⟨x, e, hx, he, hc⟩ := joinNode_cases pcall0 crypto codec st tr id n w
      x' hx'
    rw [hx]
    simp only [Option.getD_some] at hl ⊢
    rcases hc with hc | ⟨sp, trk, hsp, hse, hc⟩
    · subst hc; exact Or.inl hl
    · subst hc
      rcases ViewStep.nextNodeLocal_pcert_cases _ _ _ sp trk with h1 | h1
      · left; rw [← hsp, ← h1.1]; exact hl
      · obtain ⟨-, c0, hc0, -, hstep, hs, hpriv, -⟩ := h1
        rw [hl] at hc0
        cases hc0
        have hmono := (ViewStep.stepPriv_monotonic _ sp trk).1 c.1
          (by rw [hpriv]; rfl)
        rw [hpriv, hstep] at hmono
        obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hs
        rw [hs'] at hmono
        refine Or.inr ⟨e, he, ?_⟩
        rw [← hse, hs']
        simp only [Option.get!_some, Option.some.injEq] at hmono
        simp [hmono]

theorem sendCertified_of_invar {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hI : ChainEdgeInvar pcall0 codec st) (u : View)
    (hp : interpretPrecommitted st u = true) :
    AbstractChain.SendCertified (interpretExtra st).send (interpretCertified st) u := by
  intro b hb
  unfold interpretPrecommitted at hp
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨id, n, hn, hf⟩ := found_node st.nodes u
    (AbstractHotStuffView.nodesPrecommitSends (viewNodes st.nodes u))
    (by simp [AbstractHotStuffView.nodesPrecommitSends, Dafny.Seq.gen])
    (fun n => if n.pcommit = true then n.pcert.map (·.2) else none) val
    (by unfold AbstractHotStuffView.computePrecommitSend at hval; exact hval)
  by_cases hpc : (viewNode n u).pcommit = true
  · obtain ⟨c, hpcert, hprep⟩ := (hI.2.2.2.2.certsVoted id n u hn).1 hpc
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hI.2.2.2.1 u).1
    have hs := hI.2.2.2.2.pcertSend id n u c hn hpcert e he
    unfold interpretCertified at hb
    rw [hprep] at hb
    simp only [Option.bind_some] at hb
    cases hse : e.send with
    | none => rw [hse] at hs; cases hs
    | some s =>
      rw [hse] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      refine ⟨s.1, s.2, ?_, ?_⟩
      · simp only [interpretExtra, he, hse, Option.bind_some]
      · rw [hs]; exact hb
  · simp [hpc] at hf

theorem precommitted_of_committed {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hI : ChainEdgeInvar pcall0 codec st) (u : View)
    (hk : interpretCommitted st u = true) :
    interpretPrecommitted st u = true := by
  unfold interpretCommitted at hk
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨id, n, hn, hf⟩ := found_node st.nodes u
    (AbstractHotStuffView.nodesCommitSends (viewNodes st.nodes u))
    (by simp [AbstractHotStuffView.nodesCommitSends, Dafny.Seq.gen])
    (fun n => if n.cvote = true then n.lock.map (·.2) else none) val
    (by unfold AbstractHotStuffView.computeCommitSend at hval; exact hval)
  by_cases hcv : (viewNode n u).cvote = true
  · obtain ⟨c, -, hpre⟩ := (hI.2.2.2.2.certsVoted id n u hn).2 hcv
    unfold interpretPrecommitted
    rw [hpre]; rfl
  · simp [hcv] at hf

theorem certVoted_of_votes {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hv : VotesInvar pcall0 codec st) (u : View) (b : AbstractChain.Block)
    (hb : interpretCertified st u = some b) :
    ∃ id n pay, HonestNode st.nodes id n ∧
      (viewNode n u).pvote.map (·.2) = some pay ∧
      AbstractChain.proposalBlock pay = some b := by
  unfold interpretCertified at hb
  cases hps : AbstractHotStuffView.computePrepareSend (viewNodes st.nodes u) with
  | none => rw [hps] at hb; cases hb
  | some val =>
    rw [hps] at hb
    simp only [Option.bind_some] at hb
    obtain ⟨id, n, hn, hpv⟩ := prepare_voter_exists st.nodes u val hps
    obtain ⟨hsound, _⟩ := hv id n hn
    cases hpay : (viewNode n u).pvote with
    | none => rw [hpay] at hpv; cases hpv
    | some vp =>
      obtain ⟨val', pay⟩ := vp
      rw [hpay] at hpv
      simp only [Option.map_some, Option.some.injEq] at hpv
      subst hpv
      obtain ⟨prop, hdec, hval, _, _⟩ := hsound u val' pay hpay
      refine ⟨id, n, pay, hn, by rw [hpay]; rfl, ?_⟩
      subst hval
      simp only [AbstractChain.blockOf, HotStuffBlock.blockOfValue,
        HotStuffBlock.decodeBlock_encodeBlock, Option.bind_some] at hb
      simp [AbstractChain.proposalBlock, hdec, ← hb]

end ChainRestriction
