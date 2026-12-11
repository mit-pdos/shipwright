import Lib4H.HotStuffRound.Node
import Lib4H.HotStuffRound.Query
import Lib4H.HotStuffRound.Task
import Lib4H.HotStuffRound.HypDeadline
import Lib4H.HotStuffRound.HypReady
import Lib4H.HotStuffRound.HypRecv
import Lib4H.HotStuff.RelayedVoteImplementation
import Lib4H.RelayedVote.Interpretation
import Lib4.Pbft3.PreprepareImplementation
import Framework.Link.ParamsProof
import Framework.Linkaux.OkFrom

open Runtime (NodeID Time Event)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffRoundRestriction

def Traverses {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (aparams : List (Option HotStuffRoundAPI.Parameters)) : Prop :=
  let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
    (Nonce := Nonce)
  let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
    (Nonce := Nonce)
  let cparams := ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams

  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall aparams crypto) HotStuffRoundImplementation.context
      HotStuffRoundImplementation.interface cparams aparams
    (AbstractProtocol2Sum.spec spec1 (AbstractProtocol3.spec spec2 spec3 spec4))
    pcall AbstractHotStuffRound.spec (interpretPrivateCall pcall)
    (AbstractProtocol2Sum.contextStep spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
      _root_.AbstractPreprepare.contextStep
      (AbstractProtocol3.contextStep spec2 spec3 spec4 none none none))
    AbstractHotStuffRound.contextStep

theorem nowEnterViewEquivalence :
    (∀ qy qy', AbstractHotStuffRound.NowEnterViewEquivalence qy qy' ↔
      AbstractHotStuffRound.NowEnterViewEquivalence qy' qy) ∧
    (∀ qy qy' qy'', AbstractHotStuffRound.NowEnterViewEquivalence qy qy' ∧
      AbstractHotStuffRound.NowEnterViewEquivalence qy' qy'' →
        AbstractHotStuffRound.NowEnterViewEquivalence qy qy'') := by
  have hsym : ∀ qy qy', AbstractHotStuffRound.NowEnterViewEquivalence qy qy' →
      AbstractHotStuffRound.NowEnterViewEquivalence qy' qy := by
    intro qy qy' h u u' o o' ⟨hu, ho⟩
    exact (h u' u o' o ⟨fun p => (hu p).symm, ho.symm⟩).symm
  refine ⟨fun qy qy' => ⟨hsym qy qy', hsym qy' qy⟩, ?_⟩
  rintro qy qy' qy'' ⟨h1, h2⟩ u u'' o o'' ⟨hu, ho⟩
  rw [h1 u u'' o o'' ⟨hu, ho⟩, h2 u'' u'' o'' o'' ⟨fun _ => rfl, rfl⟩]

theorem round_queryEquivalence_eq (qy qy' : HotStuffRoundAPI.Query)
    (h : AbstractHotStuffRound.QueryEquivalence qy qy') : qy = qy' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  cases qy; cases qy'
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  congr 1
  · funext u; exact h1
  · funext u; exact h2
  · funext c; exact RuntimeLibrary.FutureOption.ext <| funext fun u => h3 c
  · funext u; exact h4
  · funext c; exact RuntimeLibrary.FutureOption.ext <| funext fun u => h5 c
  · funext u; exact h12
  · funext c; exact RuntimeLibrary.FutureOption.ext <| funext fun u => h6 c
  · funext c; exact RuntimeLibrary.FutureOption.ext <| funext fun u => h7 c
  · funext c; exact (h9 c c (fun _ => rfl)).1
  · funext c; exact (h9 c c (fun _ => rfl)).2
  · funext c; exact h8 c c (fun _ => rfl)
  · funext u ok; exact h10 u u ok ok ⟨fun _ => rfl, rfl⟩
  · funext u; exact h13 u u (fun _ => rfl)
  · funext u; exact h11

theorem queryEquivalence_refl (qy : HotStuffRoundAPI.Query) :
    AbstractHotStuffRound.QueryEquivalence qy qy := by
  refine ⟨rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro c c' hc
    have : c = c' := by
      funext pf; apply Runtime.Future.ext; funext u; exact hc pf
    rw [this]
  · intro c c' hc
    have : c = c' := by
      funext pf; apply Runtime.Future.ext; funext u; exact hc pf
    rw [this]
    exact ⟨rfl, rfl⟩
  · rintro u u' ok ok' ⟨hu, hok⟩
    have e1 : u = u' := by
      funext pf; exact RuntimeLibrary.FutureOption.ext <| funext fun x => hu pf
    have e2 : ok = ok' := Runtime.Future.ext <| funext fun x => hok
    rw [e1, e2]
  · intro u u' hu
    have e1 : u = u' := by
      funext pf; exact RuntimeLibrary.FutureOption.ext <| funext fun x => hu pf
    rw [e1]

theorem side_query_relation :
    Equivalence_.Relation AbstractHotStuffRound.QueryEquivalence := by
  refine ⟨fun qy qy' => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [round_queryEquivalence_eq _ _ h]; exact queryEquivalence_refl _
  · rw [round_queryEquivalence_eq _ _ h]; exact queryEquivalence_refl _
  rintro qy qy' qy'' ⟨h1, h2⟩
  rw [round_queryEquivalence_eq _ _ h1]
  exact h2

theorem side_queryValidCompatible {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4)) :
    ProofBuilder.QueryValidCompatible AbstractHotStuffRound.QueryEquivalence
      (AbstractHotStuffRound.QueryValid
        (interpretPrivateCall pcall0 codec) crypto codec) := by
  rintro st id evt qy qy' h
  rw [round_queryEquivalence_eq qy qy' h]

theorem preprepare_queryEquivalence_eq (q q' : PreprepareAPI.Query)
    (h : _root_.AbstractPreprepare.QueryEquivalence q q') : q = q' := by
  obtain ⟨h1, h2⟩ := h
  cases q; cases q'
  simp only at h1 h2
  congr 1
  · funext u; exact h2
  · funext u
    exact RuntimeLibrary.FutureOption.ext <| funext fun x => h1 u u (fun _ => rfl)

def voteNorm (q : RelayedVoteAPI.Query) : RelayedVoteAPI.Query :=
  { q with sendDigest := fun () => none }

def joinNorm (qy : Query) : Query :=
  ⟨qy.first, ⟨voteNorm qy.second.pp, voteNorm qy.second.p,
    voteNorm qy.second.c⟩⟩

theorem vote_queryEquivalence_eq (q q' : RelayedVoteAPI.Query)
    (h : AbstractRelayedVote.QueryEquivalence q q') : voteNorm q = voteNorm q' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases q; cases q'
  simp only at h1 h2 h3 h4 h5 h6
  simp only [voteNorm]
  congr 1
  · funext u; exact h1
  · funext c; exact RuntimeLibrary.FutureOption.ext <| funext fun u => h3 c
  · exact RuntimeLibrary.FutureOption.ext <| funext fun u => h2
  · funext u; exact h5 u u (fun _ => rfl)
  · funext c; exact h4 c c (fun _ => rfl)
  · funext u; exact h6

theorem join_queryEquivalence_eq (qy qy' : Query)
    (h : AbstractProtocol2Sum.Equivalence
      _root_.AbstractPreprepare.QueryEquivalence
      (AbstractProtocol3.Equivalence AbstractRelayedVote.QueryEquivalence
        AbstractRelayedVote.QueryEquivalence
          AbstractRelayedVote.QueryEquivalence) qy qy') :
    joinNorm qy = joinNorm qy' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases qy with ⟨f, ⟨a, b, c⟩⟩
  rcases qy' with ⟨f', ⟨a', b', c'⟩⟩
  simp only at h1 h2 h3 h4
  simp only [joinNorm]
  rw [preprepare_queryEquivalence_eq _ _ h1, vote_queryEquivalence_eq _ _ h2,
    vote_queryEquivalence_eq _ _ h3, vote_queryEquivalence_eq _ _ h4]

theorem join_contextEquivalence_refl (ctx : Context) :
    AbstractProtocol2Sum.Equivalence
      (fun c c' : PreprepareAPI.Context => c = c')
      (AbstractProtocol3.Equivalence
        (fun c c' : RelayedVoteAPI.Context => c = c')
        (fun c c' : RelayedVoteAPI.Context => c = c')
        (fun c c' : RelayedVoteAPI.Context => c = c')) ctx ctx :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem side_queryContextCompatible {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (cparams : List (Option HotStuffRoundImplementation.Parameters4)) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let vx := AbstractProtocol2Sum.spec spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
    ProofBuilder.QueryContextCompatible codec
      HotStuffRoundImplementation.context vx.Eqvqy vx.Eqvctx := by
  intro spec1 spec2 spec3 spec4 vx evt ctx qy qy' h
  have e : ∀ q : Query, HotStuffRoundImplementation.context codec evt q ctx =
      HotStuffRoundImplementation.context codec evt (joinNorm q) ctx :=
    fun _ => rfl
  rw [e qy, e qy', join_queryEquivalence_eq qy qy' h]
  exact join_contextEquivalence_refl _

theorem side_queryEquivalencePreserved {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (cparams : List (Option HotStuffRoundImplementation.Parameters4)) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let vx := AbstractProtocol2Sum.spec spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
    ProofBuilder.QueryEquivalencePreserved codec vx.Eqvqy
      AbstractHotStuffRound.QueryEquivalence
        HotStuffRoundImplementation.interface := by
  intro spec1 spec2 spec3 spec4 vx evt qy qy' h
  have e : ∀ q : Query, HotStuffRoundImplementation.interface codec evt q =
      HotStuffRoundImplementation.interface codec evt (joinNorm q) :=
    fun _ => rfl
  rw [e qy, e qy', join_queryEquivalence_eq qy qy' h]
  exact queryEquivalence_refl _

theorem side_contextEquivalencePreserved {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (cparams : List (Option HotStuffRoundImplementation.Parameters4)) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let vx := AbstractProtocol2Sum.spec spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
    ProofBuilder.ContextEquivalencePreserved codec
      HotStuffRoundImplementation.context vx.Eqvqy vx.Eqvctx Eq := by
  intro spec1 spec2 spec3 spec4 vx evt qy ctx ctx' h
  obtain ⟨-, h⟩ := h
  subst h
  exact join_contextEquivalence_refl _

theorem param_refinement_maps
    (aparams : List (Option HotStuffRoundAPI.Parameters)) :
    let cparams := ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams
    JoinNetwork2.computeParams0 cparams = aparams.map
        (Option.map fun p => (HotStuffRoundImplementation.pp p).1) ∧
    JoinNetwork2.computeParams0
        (JoinNetwork2.computeParams0 (JoinNetwork2.computeParams1 cparams)) =
      aparams.map
        (Option.map fun p => (HotStuffRoundImplementation.pp p).2.1.1) ∧
    JoinNetwork2.computeParams1
        (JoinNetwork2.computeParams0 (JoinNetwork2.computeParams1 cparams)) =
      aparams.map
        (Option.map fun p => (HotStuffRoundImplementation.pp p).2.1.2) ∧
    JoinNetwork2.computeParams1 (JoinNetwork2.computeParams1 cparams) =
      aparams.map
        (Option.map fun p => (HotStuffRoundImplementation.pp p).2.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply List.ext_getElem
    · simp [JoinNetwork2.computeParams0, JoinNetwork2.computeParams1,
          ProofBuilder.mapParams]
    · intro i h1 h2
      simp only [JoinNetwork2.computeParams0, JoinNetwork2.computeParams1,
        ProofBuilder.mapParams, Dafny.Seq.gen, List.getElem_ofFn,
          List.getElem_map]
      have hi : i < aparams.length := by simpa using h2
      cases hx : aparams[i]'hi <;> simp [hx]

theorem tick_condition_at {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (st : State P1 P2 P3 P4) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let vx := AbstractProtocol2Sum.spec spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
    vx.Tickp st → AbstractHotStuffRound.TickOk
        (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
            interpretNode st) := by
  intro spec1 spec2 spec3 spec4 vx ⟨h1, h2, h3, h4⟩
  change _root_.AbstractPreprepare.TickOkHelper st.extra.first.deadline
    st.time at h1
  change AbstractRelayedVote.TickOkHelper st.extra.second.pp.deadline
    st.time at h2
  change AbstractRelayedVote.TickOkHelper st.extra.second.p.deadline
    st.time at h3
  change AbstractRelayedVote.TickOkHelper st.extra.second.c.deadline
    st.time at h4
  show (interpretDeadline st.delay st.extra st.nodes).isSome →
    st.time ≤ (interpretDeadline st.delay st.extra st.nodes).get!
  intro hs
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  rw [hw, Option.get!_some]
  obtain ⟨-, -, hc⟩ :=
      interpretDeadline_some_cases st.delay st.extra st.nodes w hw
  unfold _root_.AbstractPreprepare.TickOkHelper at h1
  unfold AbstractRelayedVote.TickOkHelper at h2 h3 h4
  rcases hc with hc | ⟨-, -, p, hp, rfl⟩ | ⟨-, -, -, -, p, hp, rfl⟩ |
      ⟨-, -, -, -, -, -, p, hp, rfl⟩
  · have := h4 (by rw [hc]; rfl)
    rw [hc, Option.get!_some] at this
    exact this
  · have := h3 (by rw [hp]; rfl)
    rw [hp, Option.get!_some] at this
    unfold Time at *
    omega
  · have := h2 (by rw [hp]; rfl)
    rw [hp, Option.get!_some] at this
    unfold Time at *
    omega
  · have := h1 (by rw [hp]; rfl)
    rw [hp, Option.get!_some] at this
    unfold Time at *
    omega

theorem codecs_exclusive {M1 M2 M3 M4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (b : Codec.BytesT) :
    ¬ (((codecP codec).dec b).isSome = true ∧
        ((codecPC codec).dec b).isSome = true) ∧
    ¬ (((codecP codec).dec b).isSome = true ∧
        ((codecC codec).dec b).isSome = true) ∧
    ¬ (((codecPC codec).dec b).isSome = true ∧
        ((codecC codec).dec b).isSome = true) := by
  simp only [codecP, codecPC, codecC, AbstractProtocol3.codec1,
    AbstractProtocol3.codec2, AbstractProtocol3.codec3,
    AbstractProtocol3.decode1, AbstractProtocol3.decode2,
    AbstractProtocol3.decode3]
  rcases (AbstractProtocol2Sum.codec2 codec).dec b with _ | (_ | _ | _) <;>
    simp

theorem init_condition_at {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (aparams : List (Option HotStuffRoundAPI.Parameters))
    (st : State P1 P2 P3 P4) (hpat : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes aparams) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams
    let vx := AbstractProtocol2Sum.spec spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
    (vx.Init pcall0 cparams) st → Invar crypto codec st ∧
        ProofBuilder.PublicInit
        (S := AbstractHotStuffRound.sig (Codec.Bytes (Message M1 M2 M3 M4) →
            AbstractHotStuffRound.PrivateCall (Private P1 P2 P3 P4))
          (Private P1 P2 P3 P4) (Message M1 M2 M3 M4)) aparams
        (AbstractHotStuffRound.Init (interpretPrivateCall pcall0))
        (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
            interpretNode st) := by
  intro spec1 spec2 spec3 spec4 cparams vx ⟨⟨hpin1, hin1, hex1, hsend1, hdl1⟩,
    ⟨_, ⟨hpin2, hin2, hctx2, hps2, hdl2, hbr2, hdec2⟩,
      ⟨hpin3, hin3, hctx3, hps3, hdl3, hbr3, hdec3⟩,
      ⟨hpin4, hin4, hctx4, hps4, hdl4, hbr4, hdec4⟩⟩⟩
  obtain ⟨e0, e1, e2, e3⟩ := param_refinement_maps aparams
  change ProofBuilder.Params.PublicAt
    (fun p : PreprepareAPI.Parameters => p.toPublicParameters)
    st.extra.first.params (JoinNetwork2.computeParams0 cparams) at hpin1
  change ProofBuilder.Params.PublicAt
    (fun p : RelayedVoteAPI.Parameters => p.toPublicParameters)
    st.extra.second.pp.params (JoinNetwork2.computeParams0
      (JoinNetwork2.computeParams0 (JoinNetwork2.computeParams1 cparams)))
    at hpin2
  change ProofBuilder.Params.PublicAt
    (fun p : RelayedVoteAPI.Parameters => p.toPublicParameters)
    st.extra.second.p.params (JoinNetwork2.computeParams1
      (JoinNetwork2.computeParams0 (JoinNetwork2.computeParams1 cparams)))
    at hpin3
  change ProofBuilder.Params.PublicAt
    (fun p : RelayedVoteAPI.Parameters => p.toPublicParameters)
    st.extra.second.c.params
    (JoinNetwork2.computeParams1 (JoinNetwork2.computeParams1 cparams)) at hpin4
  rw [e0] at hpin1
  rw [e1] at hpin2
  rw [e2] at hpin3
  rw [e3] at hpin4
  change _root_.AbstractPreprepare.InitNodes
      (AbstractProtocol2Sum.nodes1 st.nodes) at hin1
  change AbstractRelayedVote.InitNodes
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes)) at hin2
  change AbstractRelayedVote.InitNodes
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes)) at hin3
  change AbstractRelayedVote.InitNodes
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes)) at hin4
  change _root_.AbstractPreprepare.ExistsHonest
      (AbstractProtocol2Sum.nodes1 st.nodes) at hex1
  change st.extra.first.send.isNone = true at hsend1
  change st.extra.first.deadline.isNone = true at hdl1
  change st.extra.second.pp.deadline.isNone = true at hdl2
  change st.extra.second.p.deadline.isNone = true at hdl3
  change st.extra.second.c.deadline.isNone = true at hdl4
  change st.extra.second.pp.ctxok = true at hctx2
  change st.extra.second.p.ctxok = true at hctx3
  change st.extra.second.c.ctxok = true at hctx4
  change st.extra.second.pp.pstable = true at hps2
  change st.extra.second.p.pstable = true at hps3
  change st.extra.second.c.pstable = true at hps4
  change st.extra.second.pp.broken = false at hbr2
  change st.extra.second.p.broken = false at hbr3
  change st.extra.second.c.broken = false at hbr4
  have hpos :
      0 < Partition.count (AbstractHotStuffRound.seqHonest st.nodes) := by
    rw [← seqHonest_sumNodes1]
    exact ProofBuilder.Params.existsHonest_iff_count.1 hex1
  have hnode : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.first.recv = none ∧
      st.nodes[i]!.get!.second.pp.recv = none ∧
      st.nodes[i]!.get!.second.pp.send = none ∧
      st.nodes[i]!.get!.second.pp.vproof = none ∧
      st.nodes[i]!.get!.second.p.recv = none ∧
      st.nodes[i]!.get!.second.p.send = none ∧
      st.nodes[i]!.get!.second.p.vproof = none ∧
      st.nodes[i]!.get!.second.c.recv = none ∧
      st.nodes[i]!.get!.second.c.send = none ∧
      st.nodes[i]!.get!.second.c.vproof = none ∧
      st.nodes[i]!.get!.first.retired = false ∧
      st.nodes[i]!.get!.second.pp.retired = false ∧
      st.nodes[i]!.get!.second.p.retired = false ∧
      st.nodes[i]!.get!.second.c.retired = false := by
    intro i hi hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have a1 := hin1 i n.first
      (by rw [honestNode_iff_getElem!, getElem!_sumNodes1, hn]; rfl)
    have a2 := hin2 i n.second.pp (by
      rw [honestNode_iff_getElem!, getElem!_nodes1, getElem!_sumNodes2, hn]
      rfl)
    have a3 := hin3 i n.second.p (by
      rw [honestNode_iff_getElem!, getElem!_nodes2, getElem!_sumNodes2, hn]
      rfl)
    have a4 := hin4 i n.second.c (by
      rw [honestNode_iff_getElem!, getElem!_nodes3, getElem!_sumNodes2, hn]
      rfl)
    simp only [Option.isNone_iff_eq_none] at a1 a2 a3 a4
    simp only [hn, Option.get!_some]
    exact ⟨a1.1, a2.1, a2.2.1, a2.2.2.1, a3.1, a3.2.1, a3.2.2.1, a4.1,
      a4.2.1, a4.2.2.1, a1.2, a2.2.2.2, a3.2.2.2, a4.2.2.2⟩
  have hnret : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      ¬ RetiredAt st.nodes[i]!.get! := by
    intro i hi hs
    obtain ⟨-, -, -, -, -, -, -, -, -, -, r1, r2, r3, r4⟩ := hnode i hi hs
    unfold RetiredAt
    rw [r1, r2, r3, r4]
    simp
  obtain ⟨j, nd, hjn⟩ := hex1
  obtain ⟨hj, hjs⟩ := hjn.guard
  rw [← AbstractProtocol2Sum.nodes1_spec] at hj
  rw [getElem!_sumNodes1, Option.isSome_map] at hjs
  obtain ⟨a, ha'⟩ :=
    (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat j).1
    (honestNode_iff_guard.2 ⟨hj, hjs⟩)
  have hpin : ∀ (i : Nat) (p : HotStuffRoundAPI.Parameters),
      HonestNode aparams i p → p.leader0 = st.extra.first.params.leader0 ∧
        p.view = st.extra.first.params.view := fun i p hp =>
    ⟨congrArg PreprepareAPI.PublicParameters.leader0
      (hpin1 i _ (honestNode_map.2 ⟨p, hp, rfl⟩)),
      congrArg PreprepareAPI.PublicParameters.view
        (hpin1 i _ (honestNode_map.2 ⟨p, hp, rfl⟩))⟩
  have hq2 := hpin2 j _ (honestNode_map.2 ⟨a, ha', rfl⟩)
  have hq3 := hpin3 j _ (honestNode_map.2 ⟨a, ha', rfl⟩)
  have hq4 := hpin4 j _ (honestNode_map.2 ⟨a, ha', rfl⟩)
  have hla := (hpin j a ha').1
  have hva := (hpin j a ha').2
  have hview1 : st.extra.first.params.view = st.extra.second.pp.params.view :=
    hva.symm.trans (congrArg RelayedVoteAPI.PublicParameters.view hq2)
  have hview2 : st.extra.first.params.view = st.extra.second.p.params.view :=
    hva.symm.trans (congrArg RelayedVoteAPI.PublicParameters.view hq3)
  have hview3 : st.extra.first.params.view = st.extra.second.c.params.view :=
    hva.symm.trans (congrArg RelayedVoteAPI.PublicParameters.view hq4)
  have hlead1 :
      st.extra.first.params.leader0 = st.extra.second.pp.params.leader0 :=
    hla.symm.trans (congrArg RelayedVoteAPI.PublicParameters.leader0 hq2)
  have hlead2 :
      st.extra.first.params.leader0 = st.extra.second.p.params.leader0 :=
    hla.symm.trans (congrArg RelayedVoteAPI.PublicParameters.leader0 hq3)
  have hlead3 :
      st.extra.first.params.leader0 = st.extra.second.c.params.leader0 :=
    hla.symm.trans (congrArg RelayedVoteAPI.PublicParameters.leader0 hq4)
  obtain ⟨hj0, hj1, -, -, hj4, -, -, hj7, -⟩ := hnode j hj hjs
  have hnpp : ¬ AllPreprepareDelivered st.nodes := fun h => by
    have := h j ⟨hj, hjs⟩; rw [hj0] at this; exact absurd this (by decide)
  have hnp : ¬ AllPrepareDelivered st.nodes := fun h => by
    have := h j ⟨hj, hjs⟩; rw [hj1] at this; exact absurd this (by decide)
  have hnpc : ¬ AllPrecommitDelivered st.nodes := fun h => by
    have := h j ⟨hj, hjs⟩; rw [hj4] at this; exact absurd this (by decide)
  have hnc : ¬ AllCommitDelivered st.nodes := fun h => by
    have := h j ⟨hj, hjs⟩; rw [hj7] at this; exact absurd this (by decide)
  have hcp : computePrepareSend st.nodes = none := by
    cases h : computePrepareSend st.nodes with
    | none => rfl
    | some v =>
      obtain ⟨k, hk, hks, he⟩ :=
          computePrepareSend_isSome_node st.nodes (by rw [h]; rfl)
      rw [(hnode k hk hks).2.2.1, h] at he
      cases he
  have hsend1' : st.extra.first.send = none :=
    Option.isNone_iff_eq_none.mp hsend1
  have hdl1' : st.extra.first.deadline = none :=
    Option.isNone_iff_eq_none.mp hdl1
  have hdl2' : st.extra.second.pp.deadline = none :=
    Option.isNone_iff_eq_none.mp hdl2
  have hdl3' : st.extra.second.p.deadline = none :=
    Option.isNone_iff_eq_none.mp hdl3
  have hdl4' : st.extra.second.c.deadline = none :=
    Option.isNone_iff_eq_none.mp hdl4
  have hsane : Sane st := by
    refine ⟨?_, by simp [hbr2], by simp [hbr3], by simp [hbr4], hctx2, hview1,
      hview2, hview3, hlead1, hlead2, hlead3, ?_, ?_, ?_, ?_, hpos, ?_, ?_,
      ?_⟩
    · intro i ⟨hi, his⟩
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, r1, r2, r3, r4⟩ :=
        hnode i hi his
      have hr := hnret i hi his
      simp only [a0, a1, a2, a3, a5, a6, a8, r1, r2, r3, r4, hr,
        Option.isSome_none, Option.isNone_none, Bool.false_eq_true,
        false_and, false_imp_iff, imp_self, not_false_eq_true, and_self,
        implies_true]
    · intro h; rw [hsend1'] at h; exact absurd h (by decide)
    · intro _; exact hdl1
    · intro ⟨hl1, hl2, hr⟩; exact absurd hr (hnret _ hl1 hl2)
    · intro h; rw [hdl1'] at h; exact absurd h (by decide)
    · intro h; rw [hdl2'] at h; exact absurd h (by decide)
    · intro _; exact hdl2
    · intro _; exact hdl1
  refine ⟨hsane, ?_, ?_⟩
  · intro i p hp
    obtain ⟨hpl, hpv⟩ := hpin i p hp
    exact HotStuffRoundAPI.PublicParameters.ext hpl hpv
  have hlen := ProofBuilder.semiInterpretNodes_spec interpretNode codec st
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 7
  · intro c priv cert
    obtain ⟨x1, x2, x3⟩ := codecs_exclusive c cert.votedata
    have d2 := hdec2 (codecP c) priv.prepare cert
    have d3 := hdec3 (codecPC c) priv.precommit cert
    have d4 := hdec4 (codecC c) priv.commit cert
    exact ⟨fun ⟨h1, h2⟩ => x1 ⟨d2 h1, d3 h2⟩, fun ⟨h1, h2⟩ => x2 ⟨d2 h1, d4 h2⟩,
      fun ⟨h1, h2⟩ => x3 ⟨d3 h1, d4 h2⟩⟩
  · refine (AbstractHotStuffRound.initNodes_iff _).2 fun i ⟨hi, his⟩ => ?_
    simp only [ProofBuilder.semiInterpretStateExtra] at hi his ⊢
    rw [hlen] at hi
    rw [getElem!_interpretNodes, Option.isSome_map] at his
    have hr := hnret i hi his
    obtain ⟨a0, a1, a2, -, a4, a5, a6, a7, a8, -⟩ := hnode i hi his
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp his
    rw [hn] at a0 a1 a2 a4 a5 a6 a7 a8 hr
    simp only [Option.get!_some] at a0 a1 a2 a4 a5 a6 a7 a8 hr
    simp only [getElem!_interpretNodes, hn, Option.map_some, Option.get!_some,
      interpretNodeHelper, a0, a1, a2, a4, a5, a6, a7, a8, hr,
      Option.isNone_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      and_self, decide_false, not_false_eq_true]
  · show 0 < Partition.count (AbstractHotStuffRound.seqHonest
        (ProofBuilder.semiInterpretNodes interpretNode codec st))
    rw [seqHonest_semiInterpretNodes]
    exact hpos
  · show (interpretExtraState codec st).send.isNone = true
    simp only [interpretExtraState, interpretSend, hsend1', hcp,
      Option.isSome_none, Bool.false_eq_true, and_false, ↓reduceIte,
      Option.isNone_none]
  · show decide (InterpretProtocolStable st) = true
    refine decide_eq_true (Or.inr (Or.inr
        ⟨fun h => ?_, hps2, hps3, hps4, fun i ⟨hi, his⟩ => ?_,
          fun h => ?_, fun h => ?_, fun h => ?_,
          fun i ⟨hi, his, hr⟩ => ?_, fun i ⟨hi, his, hr⟩ => ?_,
          fun i ⟨hi, his, hr⟩ => ?_⟩))
    · rw [hsend1'] at h; exact absurd h.1 (by decide)
    · obtain ⟨a0, a1, -, -, a4, -⟩ := hnode i hi his
      simp only [a0, a1, a4, Option.isSome_none, Bool.false_eq_true,
          false_imp_iff, implies_true, and_self]
    · have h' := h.1.1; rw [hcp] at h'; exact absurd h' (by decide)
    · obtain ⟨k, hk, hks, he⟩ := computePrecommitSend_isSome_node st.nodes h.1.1
      rw [(hnode k hk hks).2.2.2.2.2.1] at he
      have h' := h.1.1; rw [← he] at h'; exact absurd h' (by decide)
    · obtain ⟨k, hk, hks, he⟩ := computeCommitSend_isSome_node st.nodes h.1.1
      rw [(hnode k hk hks).2.2.2.2.2.2.2.2.1] at he
      have h' := h.1.1; rw [← he] at h'; exact absurd h' (by decide)
    · rw [(hnode i hi his).2.1] at hr; exact absurd hr (by decide)
    · rw [(hnode i hi his).2.2.2.2.1] at hr; exact absurd hr (by decide)
    · rw [(hnode i hi his).2.2.2.2.2.2.2.1] at hr; exact absurd hr (by decide)
  · show decide (InterpretContextOk st) = true
    refine decide_eq_true
        ⟨hsane, hctx2, hctx3, hctx4, fun i ⟨hi, his⟩ => ?_, ?_⟩
    · obtain ⟨-, -, -, -, a4, -, a6, a7, a8, a9, -⟩ := hnode i hi his
      have hr := hnret i hi his
      simp only [hsend1', a4, a6, a7, a8, a9, hr, Option.isSome_none,
        Option.isNone_none, Bool.false_eq_true, false_and, and_false,
        false_imp_iff, imp_self, not_false_eq_true, and_self, implies_true]
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [hdl3'] at h; exact absurd h (by decide)
      · rw [hdl4'] at h; exact absurd h (by decide)
  · show (interpretDeadline st.delay st.extra st.nodes).isNone = true
    unfold interpretDeadline
    simp only [hdl4', hdl3', hdl2', hdl1', Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  · show ¬ decide (¬ Sane st) = true
    simp [hsane]

theorem state_condition_at {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (aparams : List (Option HotStuffRoundAPI.Parameters))
    (st : State P1 P2 P3 P4) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams
    let vx := AbstractProtocol2Sum.spec spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      interpretExtraState
      interpretNode EdgeInvar
        (ProofBuilder.InitAt cparams (vx.Init pcall0 cparams))
      (ProofBuilder.PublicInit (S := AbstractHotStuffRound.sig
          (Codec.Bytes (Message M1 M2 M3 M4) →
            AbstractHotStuffRound.PrivateCall (Private P1 P2 P3 P4))
          (Private P1 P2 P3 P4) (Message M1 M2 M3 M4)) aparams
        (AbstractHotStuffRound.Init (interpretPrivateCall pcall0))) vx.Tickp
      AbstractHotStuffRound.TickOk st := by
  intro spec1 spec2 spec3 spec4 cparams vx
  exact ⟨fun hi =>
    let h := init_condition_at pcall0 crypto codec aparams st
      (hi.1.trans (ProofBuilder.honestNodes_mapParams _ _)) hi.2.2
    ⟨sane_edge crypto codec st h.1, h.2⟩,
    fun ⟨_, htick⟩ => tick_condition_at pcall0 crypto codec cparams st htick⟩

theorem query_condition_at {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (st : State P1 P2 P3 P4) (id : NodeID) (evt : Event) (qy : Query) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let vx := AbstractProtocol2Sum.spec spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec
      EdgeInvar (vx.Qyp crypto codec pcall0)
      (AbstractHotStuffRound.QueryValid (interpretPrivateCall pcall0 codec)
          crypto codec) interpretExtraState
      interpretNode HotStuffRoundImplementation.interface st id evt qy :=
  reachable_queryValid pcall0 crypto cparams codec st id evt qy

theorem context_condition_at {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let vx := AbstractProtocol2Sum.spec spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
    ProofBuilder.TransparentSemiReducedConditionsContextAt crypto codec vx.ctx0
      HotStuffRoundImplementation.context EdgeInvar interpretExtraState
      interpretNode (interpretTransition pcall0 cparams)
      (vx.Qyp crypto codec pcall0)
      (ProofBuilder.ContextStepAt (AbstractProtocol2Sum.contextStep spec1
          (AbstractProtocol3.spec spec2 spec3 spec4)
          _root_.AbstractPreprepare.contextStep
          (AbstractProtocol3.contextStep spec2 spec3 spec4 none none none))
        crypto codec pcall0)
      (ProofBuilder.ContextStepAt AbstractHotStuffRound.contextStep crypto
        codec (interpretPrivateCall pcall0))
      st tr qy := by
  intro spec1 spec2 spec3 spec4 vx ⟨_, hqv, hcs⟩
  have hcs' : AbstractHotStuffRound.HonestContextStep
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st)
      { base := tr.base,
        abs := interpretTransition pcall0 cparams crypto codec st tr qy } :=
    hcs
  refine ⟨?_, trivial⟩
  show _root_.AbstractPreprepare.ContextStep _ _
  unfold _root_.AbstractPreprepare.ContextStep
      _root_.AbstractPreprepare.RetireOk
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have hrb := restrict1_global crypto codec vx.ctx0 st tr qy g hb
    rw [hb] at hrb
    erw [hrb]
    trivial
  obtain ⟨ctx, hrb, hctx⟩ :=
    restrict1_local crypto codec vx.ctx0 st tr qy d c l hb
  obtain ⟨l', hl', -⟩ := sumLockstep1_local codec d ctx l
  rw [hb] at hrb
  erw [hrb, hl']
  intro node hn
  obtain ⟨a, b, rfl⟩ := honestNode_iff_get!.1 hn
  have hd1 : d < st.nodes.length ∧ st.nodes[d]!.isSome := by
    refine ⟨by
      have a' : d < (AbstractProtocol2Sum.nodes1 st.nodes).length := a
      rwa [← AbstractProtocol2Sum.nodes1_spec] at a', ?_⟩
    have b' : (AbstractProtocol2Sum.nodes1 st.nodes)[d]!.isSome := b
    rw [getElem!_sumNodes1] at b'; simpa using b'
  obtain ⟨q, hq, -⟩ :=
    queryOk_dest pcall0 crypto cparams codec st tr qy d c l hqv hb hd1
  rw [hctx q hq hd1]
  unfold AbstractHotStuffRound.HonestContextStep
    AbstractHotStuffRound.ContextStep at hcs'
  simp only [hb] at hcs'
  have hhon : HonestNode
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st).nodes d
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st).nodes[d]!.get! :=
    honestNode_iff_get!.2 ⟨by
      simp only [ProofBuilder.semiInterpretStateExtra,
        ProofBuilder.semiInterpretNodes_spec]; exact hd1.1, by
      simp only [ProofBuilder.semiInterpretStateExtra]
      rw [interpretNodes_isSome]; exact hd1.2, rfl⟩
  obtain ⟨hvx, hret⟩ := hcs' ⟨_, hhon⟩
  have hret' := hret _ hhon
  unfold AbstractHotStuffRound.RetireOk at hret'
  simp only [ProofBuilder.semiInterpretStateExtra] at hret' hvx
  rw [interpretNodes_get codec st d hd1.2] at hret'
  rw [show (AbstractProtocol2Sum.state1 st).nodes[d]!.get! =
      st.nodes[d]!.get!.first from nodes1_get st.nodes d]
  refine ⟨fun hr => ?_, fun hs => ?_⟩
  · exact hret' (by
      simp only [interpretNodeHelper, decide_eq_true_eq]
      unfold RetiredAt; simp only [hr, true_or])
  · have hsend : (interpretExtraState codec st).send =
        some (st.extra.first.send.get!.1, some st.extra.first.send.get!.2) := by
      have hs' : st.extra.first.send.isSome = true := hs
      simp only [interpretExtraState, interpretSend, hs', ↓reduceIte]
    unfold AbstractHotStuffRound.ValidContextExtra at hvx
    rw [hsend] at hvx
    exact hvx ⟨rfl, rfl⟩

def RoundHyps (M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type) : Prop :=
  ∀ (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query),
    Invar crypto codec st → LatchStep st tr →
      RoundTaskHyps pcall0 crypto codec st tr qy

theorem roundHyps_holds {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type} :
    RoundHyps M1 M2 M3 M4 P1 P2 P3 P4 Nonce := by
  intro pcall0 crypto codec st tr qy _ _
  have h3 : FreshSendNotReady pcall0 crypto codec st tr qy :=
    fun h1' hl' h2' hico' => freshSendNotReady_holds pcall0 crypto [] codec st tr qy
      h1' hl' h2' hico' (freshStepNoPrepareVote_holds pcall0 crypto [] codec st tr qy h1' hl' h2')
      h1' hl' h2' hico'
  exact ⟨voteDeadlineReadyNext_holds pcall0 crypto codec st tr qy,
    readyNext_holds pcall0 crypto codec st tr qy,
    childrenCertNext_holds pcall0 crypto codec st tr qy, h3,
    recvKeptNext_holds pcall0 crypto codec st tr qy⟩

theorem transition_condition_at {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hyps : RoundHyps M1 M2 M3 M4 P1 P2 P3 P4 Nonce) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let vx := AbstractProtocol2Sum.spec spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx.ctx0 HotStuffRoundImplementation.context EdgeInvar
        interpretExtraState interpretNode
      (interpretTransition pcall0 cparams) (vx.extra' crypto codec pcall0)
      (AbstractHotStuffRound.nextBase (interpretPrivateCall pcall0 codec)
          crypto codec) (vx.node' crypto codec pcall0) vx.Tickp
            (vx.Qyp crypto codec pcall0)
        (ProofBuilder.ContextStepAt AbstractHotStuffRound.contextStep crypto
          codec (interpretPrivateCall pcall0))
      st tr qy := by
  intro spec1 spec2 spec3 spec4 vx ⟨hinv, hqv, _⟩
  have hs := (simplify_next pcall0 crypto cparams codec vx.ctx0 st tr qy hqv).2
  have key :
      ∀ X, X = next (applyCodec pcall0 codec) crypto codec vx.ctx0 st tr qy →
      EdgeInvar crypto codec X ∧ interpretExtraState codec X =
        AbstractHotStuffRound.nextBase
          ((interpretPrivateCall pcall0) codec) crypto codec
          (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
              interpretNode st)
          { base := tr.base, abs := interpretTransition pcall0 cparams crypto
              codec st tr qy } := by
    rintro X rfl
    by_cases hg : Invar crypto codec st ∧ LatchStep st tr
    · exact ⟨sane_edge crypto codec _
          (reachable_invar_next pcall0 crypto cparams codec st tr qy
              hg.1 hg.2 hqv),
        reachable_nextExtra pcall0 crypto cparams codec st tr qy hg.1 hg.2 hqv
          (hyps pcall0 crypto codec st tr qy hg.1 hg.2)
          (nodeBridge_holds pcall0 crypto cparams codec st tr qy hg.1 hg.2
            hqv)⟩
    · exact broken_nextExtra pcall0 crypto cparams codec st tr qy hinv hqv hg
  exact key _ hs

theorem abs_nextNodes_getElem!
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

theorem transition_node_condition_at {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (id : NodeID) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let vx := AbstractProtocol2Sum.spec spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0 HotStuffRoundImplementation.context EdgeInvar
        interpretExtraState interpretNode
      (interpretTransition pcall0 cparams) (vx.extra' crypto codec pcall0)
      (AbstractHotStuffRound.nextBase (interpretPrivateCall pcall0 codec)
          crypto codec) (vx.node' crypto codec pcall0)
      (AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
          crypto codec) vx.Tickp (vx.Qyp crypto codec pcall0)
        (ProofBuilder.ContextStepAt AbstractHotStuffRound.contextStep crypto
          codec (interpretPrivateCall pcall0))
      st tr qy id := by
  intro spec1 spec2 spec3 spec4 vx h
  have hinv := h.1
  have hqv := h.2.1
  have hid : id < st.nodes.length ∧ st.nodes[id]!.isSome :=
    ⟨h.2.2.1, h.2.2.2.1⟩
  have hn : st.nodes[id]!.get h.2.2.2.1 = st.nodes[id]!.get! := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hid.2
    simp only [hx, Option.get_some, Option.get!_some]
  dsimp only
  rw [hn]
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ d c l =>
    have hR : interpretNode codec
        (next (applyCodec pcall0 codec) crypto codec vx.ctx0 st
            ⟨.local_ d c l, abs⟩ qy) id
        (next (applyCodec pcall0 codec) crypto codec vx.ctx0 st
          ⟨.local_ d c l, abs⟩ qy).nodes[id]!.get! =
        AbstractHotStuffRound.nextNode
          ((interpretPrivateCall pcall0) codec) crypto codec
          (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
              interpretNode st)
          { base := .local_ d c l,
            abs := interpretTransition pcall0 cparams crypto codec st
              ⟨.local_ d c l, abs⟩ qy }
          id (interpretNode codec st id st.nodes[id]!.get!) := by
      by_cases hg : Invar crypto codec st ∧ LatchStep st ⟨.local_ d c l, abs⟩
      · exact reachable_node_next_local pcall0 crypto cparams codec st
          ⟨.local_ d c l, abs⟩ qy id hg.1 hg.2 hid hqv trivial
      · exact broken_node_next pcall0 crypto cparams codec st
          ⟨.local_ d c l, abs⟩ qy id hinv hid hqv trivial hg
    have hS := (simplify_next pcall0 crypto cparams codec vx.ctx0 st
        ⟨.local_ d c l, abs⟩ qy hqv).2
    have key :
        ∀ (X : State P1 P2 P3 P4) (rtr : AbstractNetwork.Transition Context
        Nonce (ExtraTransition P1 P2 P3 P4)),
        X = next (applyCodec pcall0 codec) crypto codec vx.ctx0 st
          ⟨.local_ d c l, abs⟩ qy →
        X.nodes = ProofBuilder.nextNodes (vx.node' crypto codec pcall0) st rtr →
        interpretNode codec X id
          ((vx.node' crypto codec pcall0) st rtr id st.nodes[id]!.get!) =
          AbstractHotStuffRound.nextNode
            ((interpretPrivateCall pcall0) codec) crypto codec
            (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
                interpretNode st)
            { base := .local_ d c l,
              abs := interpretTransition pcall0 cparams crypto codec st
                ⟨.local_ d c l, abs⟩ qy }
            id (interpretNode codec st id st.nodes[id]!.get!) := by
      rintro X rtr rfl hX
      have hR' : interpretNode codec
          (next (applyCodec pcall0 codec) crypto codec vx.ctx0 st
              ⟨.local_ d c l, abs⟩ qy) id
          (next (applyCodec pcall0 codec) crypto codec vx.ctx0 st
            ⟨.local_ d c l, abs⟩ qy).nodes[id]!.get!
          = _ := hR
      rw [← hR']
      show interpretNodeHelper _ = interpretNodeHelper _
      congr 1
      rw [hX, abs_nextNodes_getElem!]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hid.2
      simp only [hx, Option.map_some, Option.get!_some]
    exact key _ _ hS rfl

theorem transition_task_condition_at {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (atask : AbstractHotStuffRound.Task)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hyps : RoundHyps M1 M2 M3 M4 P1 P2 P3 P4 Nonce) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let vx := AbstractProtocol2Sum.spec spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec vx.ctx0
      HotStuffRoundImplementation.context EdgeInvar Orders.Nat_
        interpretExtraState interpretNode
      (interpretTransition pcall0 cparams) measure_
        (vx.extra' crypto codec pcall0) (vx.node' crypto codec pcall0)
        vx.Tickp (vx.Qyp crypto codec pcall0) (vx.Fair crypto codec pcall0)
      (AbstractHotStuffRound.Fair (interpretPrivateCall pcall0 codec)
          crypto codec)
        (ProofBuilder.ContextStepAt AbstractHotStuffRound.contextStep crypto
          codec (interpretPrivateCall pcall0)) atask st tr qy := by
  intro spec1 spec2 spec3 spec4 vx ⟨hinv, hqv, _⟩
  by_cases hg : Invar crypto codec st ∧ LatchStep st tr
  swap
  · intro brtr rtr ast atr st'
    exact Or.inl
        (broken_task pcall0 crypto cparams codec atask st tr qy hinv hqv hg)
  by_cases hd : atask.dest < st.nodes.length ∧ st.nodes[atask.dest]!.isSome
  · have hS :=
        (simplify_next pcall0 crypto cparams codec vx.ctx0 st tr qy hqv).2
    have hI :=
        reachable_invar_next pcall0 crypto cparams codec st tr qy hg.1 hg.2 hqv
    have hT :=
      reachable_task pcall0 crypto cparams codec atask st tr qy atask.dest
      hg.1 hg.2 hd hqv hI (hyps pcall0 crypto codec st tr qy hg.1 hg.2)
    intro brtr rtr ast atr st'
    have hst' :
        st' = next (applyCodec pcall0 codec) crypto codec vx.ctx0 st tr qy := hS
    rw [hst']
    exact hT
  · left
    show AbstractHotStuffRound.FairHelper
      (interpretPrivateCall pcall0 codec) crypto codec
      atask (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st) _
    rw [AbstractHotStuffRound.fairHelper_old]
    have hnd : ¬ (atask.dest <
        (ProofBuilder.semiInterpretNodes interpretNode codec st).length ∧
        (ProofBuilder.semiInterpretNodes interpretNode codec
            st)[atask.dest]!.isSome) := by
      rw [ProofBuilder.semiInterpretNodes_spec, getElem!_semiInterpretNodes,
          Option.isSome_map]
      exact hd
    simp only [ProofBuilder.semiInterpretStateExtra, hnd, ↓reduceIte]

theorem traversal {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (aparams : List (Option HotStuffRoundAPI.Parameters))
    (hyps : RoundHyps M1 M2 M3 M4 P1 P2 P3 P4 Nonce) :
    Traverses pcall0 crypto codec aparams :=
  ⟨Orders.nat_spec, side_query_relation,
    side_queryContextCompatible pcall0 crypto codec
      (ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams),
    side_queryEquivalencePreserved pcall0 crypto codec
      (ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams),
    side_contextEquivalencePreserved pcall0 crypto codec
      (ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams),
    side_queryValidCompatible pcall0 crypto codec,
    fun st => state_condition_at pcall0 crypto codec aparams st,
    fun st id evt qy => query_condition_at pcall0 crypto codec
      (ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams) st id
        evt qy,
    fun st tr qy => transition_condition_at pcall0 crypto codec
      (ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams) st tr qy hyps,
    fun st tr qy id => transition_node_condition_at pcall0 crypto
      codec (ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams)
        st tr qy id,
    fun atask st tr qy => transition_task_condition_at pcall0 crypto codec
      (ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams)
      atask st tr qy hyps,
    fun st tr qy => context_condition_at pcall0 crypto codec
      (ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams) st tr
        qy⟩

noncomputable def proof {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type} :
    ProofBuilder.Edge Nonce Nat
      (sig (PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4) P1 P2 P3 P4
        (Message M1 M2 M3 M4)) (AbstractHotStuffRound.sig
        (Codec.Bytes (Message M1 M2 M3 M4) →
        AbstractHotStuffRound.PrivateCall (Private P1 P2 P3 P4))
        (Private P1 P2 P3 P4) (Message M1 M2 M3 M4)) :=
  let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
    (Nonce := Nonce)
  let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
    (Nonce := Nonce)

  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.Agree
              (fun p : PreprepareAPI.Parameters => p.toPublicParameters))
          (ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.TreeFrom2ParamsOk
              (ProofBuilder.Params.Agree
                (fun p : RelayedVoteAPI.Parameters => p.toPublicParameters))
              (ProofBuilder.Params.Agree
                (fun p : RelayedVoteAPI.Parameters => p.toPublicParameters)))
            (ProofBuilder.Params.Agree
              (fun p : RelayedVoteAPI.Parameters => p.toPublicParameters))),
        vx := AbstractProtocol2Sum.spec spec1
          (AbstractProtocol3.spec spec2 spec3 spec4) },
    aspec := AbstractHotStuffRound.proofSpec,
    apcall := interpretPrivateCall (M1 := M1) (M2 := M2) (M3 := M3)
      (M4 := M4) (P1 := P1) (P2 := P2) (P3 := P3) (P4 := P4),
    prog := HotStuffRoundImplementation.edge,
    cContextStep := AbstractProtocol2Sum.contextStep spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
      _root_.AbstractPreprepare.contextStep
      (AbstractProtocol3.contextStep spec2 spec3 spec4 none none none),
    aContextStep := AbstractHotStuffRound.contextStep }

theorem param_refinement {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (aparams : List (Option HotStuffRoundAPI.Parameters))
    (h1 : (proof (M1 := M1) (M2 := M2) (M3 := M3) (M4 := M4) (P1 := P1)
        (P2 := P2) (P3 := P3) (P4 := P4) (Nonce := Nonce)).aspec.ParamsOk
          aparams) :
    (proof (M1 := M1) (M2 := M2) (M3 := M3) (M4 := M4) (P1 := P1) (P2 := P2)
        (P3 := P3) (P4 := P4) (Nonce := Nonce)).cspec.ParamsOk
      (ProofBuilder.mapParams
        (proof (M1 := M1) (M2 := M2) (M3 := M3) (M4 := M4) (P1 := P1)
        (P2 := P2) (P3 := P3) (P4 := P4) (Nonce := Nonce)).prog.pp
          aparams) := by
  obtain ⟨e0, e1, e2, e3⟩ := param_refinement_maps aparams
  obtain ⟨pub, hpub⟩ : ProofBuilder.Params.Agree
      (fun p : HotStuffRoundAPI.Parameters => p.toPublicParameters)
        aparams := h1
  simp only [proof, ProofBuilder.TreeFrom2ParamsOk,
      HotStuffRoundImplementation.edge]
  rw [e0, e1, e2, e3]
  have hev : ∀ (g : _ → RelayedVoteAPI.Parameters),
      (∀ p, (g p).leader0 = p.leader0) → (∀ p, (g p).view = p.view) →
      ProofBuilder.Params.Agree
        (fun p : RelayedVoteAPI.Parameters => p.toPublicParameters)
        (aparams.map (Option.map g)) := by
    intro g hl hv
    refine ⟨{ leader0 := pub.leader0, view := pub.view }, fun k q hq => ?_⟩
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    exact RelayedVoteAPI.PublicParameters.ext
      ((hl a).trans
          (congrArg HotStuffRoundAPI.PublicParameters.leader0 (hpub k a ha)))
      ((hv a).trans
          (congrArg HotStuffRoundAPI.PublicParameters.view (hpub k a ha)))
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨{ leader0 := pub.leader0, view := pub.view }, fun k q hq => ?_⟩
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    exact PreprepareAPI.PublicParameters.ext
      (congrArg HotStuffRoundAPI.PublicParameters.leader0 (hpub k a ha))
      (congrArg HotStuffRoundAPI.PublicParameters.view (hpub k a ha))
  · exact hev _ (fun p => rfl) (fun p => rfl)
  · exact hev _ (fun p => rfl) (fun p => rfl)
  · exact hev _ (fun p => rfl) (fun p => rfl)

theorem proof_ok {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type} [DecidableEq M1]
    [DecidableEq M2] [DecidableEq M3] [DecidableEq M4] : ProofBuilder.EdgeOk
      (proof (M1 := M1) (M2 := M2) (M3 := M3) (M4 := M4) (P1 := P1)
        (P2 := P2) (P3 := P3) (P4 := P4) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params _
  exact ⟨param_refinement params,
    traversal pcall crypto codec params roundHyps_holds⟩

def LeaderNamed (params : List (Option HotStuffRoundAPI.Parameters)) : Prop :=
  ∀ (i : Nat) (p : HotStuffRoundAPI.Parameters), HonestNode params i p →
    p.leader0 < p.size

theorem leaderNamed_map {params : List (Option HotStuffRoundAPI.Parameters)}
    (h : LeaderNamed params)
    (g : HotStuffRoundAPI.Parameters → RelayedVoteAPI.Parameters)
    (hl : ∀ a, (g a).leader0 = a.leader0) (hs : ∀ a, (g a).size = a.size) :
    RelayedRemoveNetwork.LeaderNamed (params.map (Option.map g)) := by
  intro i q hq
  obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
  rw [hl a, hs a]
  exact h i a ha

theorem proof_from {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type} [DecidableEq M1]
    [DecidableEq M2] [DecidableEq M3] [DecidableEq M4] :
    ProofBuilderImplementation.EdgeFrom
      (fun dir p => ProofBuilder.Params.UI dir p ∧ LeaderNamed p)
      (fun dir => ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UIE dir)
        (ProofBuilder.TreeFrom2ParamsOk
          (ProofBuilder.TreeFrom2ParamsOk
            (fun p => ProofBuilder.Params.UI dir p ∧
              RelayedRemoveNetwork.LeaderNamed p)
            (fun p => ProofBuilder.Params.UI dir p ∧
              RelayedRemoveNetwork.LeaderNamed p))
          (fun p => ProofBuilder.Params.UI dir p ∧
            RelayedRemoveNetwork.LeaderNamed p)))
      (proof (M1 := M1) (M2 := M2) (M3 := M3) (M4 := M4) (P1 := P1)
          (P2 := P2) (P3 := P3) (P4 := P4) (Nonce := Nonce)) := by
  refine ⟨proof_ok, fun _ _ _ => trivial, fun dir params h => ?_⟩
  have hu := HotStuffRoundImplementation.pp_ui h.1
  have hn := leaderNamed_map h.2
    (fun a => (HotStuffRoundImplementation.pp a).2.2) (fun _ => rfl)
    (fun _ => rfl)
  simp only [ProofBuilder.TreeFrom2ParamsOk,
    ProofBuilder.Params.computeParams0_map,
    ProofBuilder.Params.computeParams1_map,
    ProofBuilder.Params.mapParams_map, List.map_map,
    Option.map_comp_map] at hu ⊢
  exact ⟨hu.1, ⟨⟨⟨hu.2.1.1, hn⟩, ⟨hu.2.1.2, hn⟩⟩, ⟨hu.2.2, hn⟩⟩⟩

end HotStuffRoundRestriction
