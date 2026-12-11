import Framework.Linkaux.OkFrom
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Lib4.Preprepare.RemoveNetwork
import Lib4.Top.RsmTree
import Lib4H.RelayedVote.Proof
import Lib4H.HSViewChangeVote.Reachable
import Lib4H.HotStuffRound.Proof
import Lib4H.HotStuffView.Traversal
import Lib4H.Chain.LiveAdvance
import Lib4H.ChainState.Proof
import Lib4H.RClients.Proof
import Lib4H.HotStuff.HotStuffMain

open Classical

namespace HotStuffTopLevel

open ProofBuilderImplementation ProofBuilder.Params
open Runtime (Directory)
open ChainRestriction (ChainFrom ConsecutiveHonestN consecutiveHonestN_map)

structure EdgeHyp {PP PC M CN NN O APP APC : Type} {S : ProofBuilder.Sig PP PC M}
    (t : ProofBuilder.Tree CN NN O S) (AO : Type)
    (AS : ProofBuilder.Sig APP APC M)
    (prog : ProgramBuilder.Edge M PP APP S.Context S.Query AS.Context AS.Query)
    (aspec : ProofBuilder.Spec AS NN) (actx : AS.ContextStep NN)
    (V : Directory → List (Option APP) → Prop)
    (U : Directory → List (Option PP) → Prop) [DecidableEq M] where
  ref : PC → List (Option APP) → EnumeratedNetwork.Cryptosystem NN →
    ProofBuilder.AbstractEdge S.ExtraState AS.ExtraState S.ExtraTransition AS.ExtraTransition
      S.Node AS.Node M S.Query AS.Context NN S.Task AS.Task AO
  apcall : PC → APC
  implParamsOk : Directory → List (Option APP) → Prop
  from_ : EdgeFromAt V U t
    ({ ref := ref, cspec := t.spec, aspec := aspec, apcall := apcall,
       prog := prog, ImplParamsOk := implParamsOk,
       cContextStep := t.ContextStep, aContextStep := actx } :
      ProofBuilder.Edge NN AO S AS)

namespace EdgeHyp

variable {PP PC M CN NN O APP APC : Type} {S : ProofBuilder.Sig PP PC M}
  {t : ProofBuilder.Tree CN NN O S} {AO : Type}
  {AS : ProofBuilder.Sig APP APC M}
  {prog : ProgramBuilder.Edge M PP APP S.Context S.Query AS.Context AS.Query}
  {aspec : ProofBuilder.Spec AS NN} {actx : AS.ContextStep NN}
  {V : Directory → List (Option APP) → Prop}
  {U : Directory → List (Option PP) → Prop} [DecidableEq M]

noncomputable def edge (h : EdgeHyp t AO AS prog aspec actx V U) :
    ProofBuilder.Edge NN AO S AS :=
  { ref := h.ref, cspec := t.spec, aspec := aspec, apcall := h.apcall,
    prog := prog, ImplParamsOk := h.implParamsOk,
    cContextStep := t.ContextStep, aContextStep := actx }

noncomputable def tree (h : EdgeHyp t AO AS prog aspec actx V U) :
    ProofBuilder.Tree CN NN (AO × O) AS :=
  treeAddEdge t h.edge

theorem tree_spec (h : EdgeHyp t AO AS prog aspec actx V U) :
    h.tree.spec = aspec := rfl

theorem tree_contextStep (h : EdgeHyp t AO AS prog aspec actx V U) :
    h.tree.ContextStep = actx := rfl

theorem tree_prog (h : EdgeHyp t AO AS prog aspec actx V U) :
    h.tree.prog = ProgramBuilder.fold1 { leaf := t.prog, edge := prog } := rfl

theorem tree_ok (h : EdgeHyp t AO AS prog aspec actx V U) (ht : OkFrom U t) :
    OkFrom V h.tree :=
  build_edge_from_at ht h.from_ rfl rfl rfl

noncomputable def ofEdgeAt (ee : ProofBuilder.Edge NN AO S AS)
    (hprog : ee.prog = prog) (haspec : ee.aspec = aspec)
    (hactx : ee.aContextStep = actx) (hvx : t.spec.vx = ee.cspec.vx)
    (hpar : t.spec.ParamsOk = ee.cspec.ParamsOk)
    (hcctx : t.ContextStep = ee.cContextStep) (hfrom : EdgeFromAt V U t ee) :
    EdgeHyp t AO AS prog aspec actx V U :=
  { ref := ee.ref, apcall := ee.apcall, implParamsOk := ee.ImplParamsOk,
    from_ := by
      obtain ⟨ref, cspec, aspec', apcall, prog', impl, cctx, actx'⟩ := ee
      have hc : cspec = t.spec := by
        cases cspec
        cases hts : t.spec
        rw [hts] at hvx hpar
        simp only at hvx hpar
        subst hvx hpar
        rfl
      simp only at hprog haspec hactx hcctx
      subst hprog haspec hactx hcctx hc
      exact hfrom }

noncomputable def ofEdge (ee : ProofBuilder.Edge NN AO S AS)
    (hprog : ee.prog = prog) (haspec : ee.aspec = aspec)
    (hactx : ee.aContextStep = actx) (hvx : t.spec.vx = ee.cspec.vx)
    (hpar : t.spec.ParamsOk = ee.cspec.ParamsOk)
    (hcctx : t.ContextStep = ee.cContextStep) (hfrom : EdgeFrom V U ee) :
    EdgeHyp t AO AS prog aspec actx V U :=
  ofEdgeAt ee hprog haspec hactx hvx hpar hcctx
    ⟨fun crypto addr codec params => hfrom.1 _ crypto addr codec params,
      hfrom.2.1, hfrom.2.2⟩

end EdgeHyp

noncomputable def roundTree {Nonce : Type} :=
  treeAddEdge (ProofBuilderAux2.treeFrom2
      (treeFromLeaf (PreprepareRemoveNetwork.proof (Nonce := Nonce)))
      (ProofBuilderAux3.treeFrom3
        (treeFromLeaf (RelayedRemoveNetwork.proof (Nonce := Nonce)))
        (treeFromLeaf (RelayedRemoveNetwork.proof (Nonce := Nonce)))
        (treeFromLeaf (RelayedRemoveNetwork.proof (Nonce := Nonce)))))
    HotStuffRoundRestriction.proof

theorem roundTree_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom (fun dir p => UI dir p ∧ HotStuffRoundRestriction.LeaderNamed p)
      (roundTree (Nonce := Nonce)) :=
  build_edge_from
    (build_from2 (build_leaf_from PreprepareRemoveNetwork.proof_from)
      (build_from3 (build_leaf_from RelayedRemoveNetwork.proof_from)
        (build_leaf_from RelayedRemoveNetwork.proof_from)
        (build_leaf_from RelayedRemoveNetwork.proof_from)))
    HotStuffRoundRestriction.proof_from rfl rfl rfl

noncomputable def viewJoin {Nonce : Type} :=
  ProofBuilderAux2.treeFrom2 (roundTree (Nonce := Nonce))
    (treeFromLeaf (HSViewChangeRemoveNetwork.proof (Nonce := Nonce)))

abbrev RoundMessage :=
  HotStuffRoundRestriction.Message PreprepareImplementation.Message
    RelayedVoteImplementation.Message RelayedVoteImplementation.Message
    RelayedVoteImplementation.Message

abbrev ViewMessage :=
  JoinProgram2Sum.U2 RoundMessage HSViewChangeVoteImplementation.Message

def ViewJoinFrom (dir : Directory) :
    List (Option HotStuffViewImplementation.Parameters2) → Prop :=
  ProofBuilder.TreeFrom2ParamsOk
    (fun p => UI dir p ∧ HotStuffRoundRestriction.LeaderNamed p) (UI dir)

theorem viewJoin_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom ViewJoinFrom (viewJoin (Nonce := Nonce)) :=
  build_from2 roundTree_ok
    (build_leaf_from HSViewChangeRemoveNetwork.proof_from)

def ViewFrom (dir : Directory)
    (p : List (Option HotStuffViewAPI.Parameters)) : Prop :=
  UI dir p ∧ HotStuffViewRestriction.LeaderNamed p

section upper

variable {Nonce PV OV : Type}

abbrev ViewHyp (Nonce PV OV : Type) :=
  EdgeHyp (viewJoin (Nonce := Nonce)) OV
    (AbstractHotStuffView.sig
      (Codec.Bytes _ → AbstractHotStuffView.PrivateCall PV) PV _)
    HotStuffViewImplementation.edge AbstractHotStuffView.proofSpec
    AbstractHotStuffView.contextStep ViewFrom ViewJoinFrom

abbrev RoundPrivate :=
  HotStuffRoundRestriction.Private PreprepareRemoveNetwork.Private
    RelayedRemoveNetwork.Private RelayedRemoveNetwork.Private
    RelayedRemoveNetwork.Private

abbrev ViewPrivate :=
  HotStuffViewRestriction.Private RoundPrivate HSViewChangeRemoveNetwork.Private

noncomputable def viewHyp {Nonce : Type} :
    ViewHyp Nonce ViewPrivate Nat :=
  EdgeHyp.ofEdge HotStuffViewRestriction.proof rfl rfl rfl rfl rfl rfl
    HotStuffViewRestriction.proof_from

noncomputable def viewTree (hv : ViewHyp Nonce PV OV) := hv.tree

theorem viewTree_ok [Nonempty Nonce] (hv : ViewHyp Nonce PV OV) :
    OkFrom ViewFrom (viewTree hv) :=
  hv.tree_ok viewJoin_ok

noncomputable def viewsJoin (hv : ViewHyp Nonce PV OV) :=
  treeOverNat (ChainImplementation.pp0 (viewTree hv).prog.pp0)
    ChainImplementation.pp (viewTree hv)

def ViewsJoinFrom (dir : Directory) :
    List (Option ChainAPI.Parameters) → Prop :=
  ProofBuilder.TreeOverNatParamsOk (ViewFrom dir) ChainImplementation.pp

theorem viewsJoin_ok [Nonempty Nonce] (hv : ViewHyp Nonce PV OV) :
    OkFrom ViewsJoinFrom (viewsJoin hv) :=
  build_overNat_from _ _ (viewTree_ok hv)

noncomputable def chainProg (hv : ViewHyp Nonce PV OV) :
    ProgramBuilder.Edge (Nat × ViewMessage) ChainAPI.Parameters
      ChainAPI.Parameters (JoinProgram.MapContext Nat HotStuffViewAPI.Context)
      (ProgramBuilder.NatQuery HotStuffViewAPI.Query) ChainAPI.Context
      ChainAPI.Query :=
  ProgramBuilder.Edge.mk (ChainImplementation.pp0 (viewTree hv).prog.pp0)
    Function_.identity ChainImplementation.context ChainImplementation.interface

theorem chainProg_eq (hv : ViewHyp Nonce PV OV) :
    chainProg hv = ChainImplementation.edge := rfl

abbrev ChainHyp (hv : ViewHyp Nonce PV OV) (PC OC : Type) :=
  EdgeHyp (viewsJoin hv) OC
    (AbstractChain.sig (Codec.Bytes _ → AbstractChain.PrivateCall PC) PC _)
    (chainProg hv) AbstractChain.proofSpec AbstractChain.contextStep ChainFrom
    ViewsJoinFrom

variable {hv : ViewHyp Nonce PV OV} {PC OC : Type}

noncomputable def chainTree (hc : ChainHyp hv PC OC) := hc.tree

theorem chainTree_ok [Nonempty Nonce] (hc : ChainHyp hv PC OC) :
    OkFrom ChainFrom (chainTree hc) :=
  hc.tree_ok (viewsJoin_ok hv)

end upper

theorem honestCard_eq_count {N : Type} (nodes : List (Option N)) :
    ((Finset.range nodes.length).filter (fun i => ∃ a, HonestNode nodes i a)).card =
      (nodes.map Option.isSome).count true := by
  induction nodes with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.count_cons, ← ih]
    cases x <;> simp [HonestNode]
theorem consecutive_of_majority {N : Type} (nodes : List (Option N))
    (h : nodes.length < 2 *
      ((Finset.range nodes.length).filter (fun i => ∃ a, HonestNode nodes i a)).card) :
    ∃ i a b, HonestNode nodes i a ∧ HonestNode nodes ((i + 1) % nodes.length) b := by
  by_contra hno
  push Not at hno
  generalize hn : nodes.length = n at h hno
  set S := (Finset.range n).filter (fun i => ∃ a, HonestNode nodes i a) with hS
  have hpos : 0 < n := by
    by_contra h0
    have h00 : n = 0 := by omega
    subst h00
    simp [hS] at h
  have himg : S.image (fun i => (i + 1) % n) ⊆ Finset.range n \ S := by
    intro j hj
    simp only [Finset.mem_image, hS, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨i, ⟨_, a, ha⟩, rfl⟩ := hj
    simp only [Finset.mem_sdiff, Finset.mem_range, hS, Finset.mem_filter, not_and, not_exists]
    exact ⟨Nat.mod_lt _ hpos, fun _ b hb => hno i a b ha hb⟩
  have hinj : Set.InjOn (fun i => (i + 1) % n) (S : Set Nat) := by
    intro x hx y hy hxy
    simp only [hS, Finset.coe_filter, Finset.mem_range] at hx hy
    simp only at hxy
    have hx' := hx.1; have hy' := hy.1
    by_cases hx1 : x + 1 < n <;> by_cases hy1 : y + 1 < n
    · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hxy; omega
    · rw [Nat.mod_eq_of_lt hx1, show y + 1 = n by omega, Nat.mod_self] at hxy; omega
    · rw [Nat.mod_eq_of_lt hy1, show x + 1 = n by omega, Nat.mod_self] at hxy; omega
    · omega
  have h1 := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
    Finset.card_range] at h1
  have h2 : S.card ≤ n := by
    simpa using Finset.card_le_card (Finset.filter_subset (fun i => ∃ a, HonestNode nodes i a) (Finset.range n))
  rw [← hS] at h1
  omega

theorem consecutive_of_quorum {N : Type} {nodes : List (Option N)}
    (h : HonestQuorum nodes) :
    ConsecutiveHonestN nodes := by
  apply consecutive_of_majority
  rw [honestCard_eq_count]
  unfold HonestQuorum at h
  simp only [Quorum.supermajority, Partition.count, EnumeratedNetwork.honestNodes,
    List.length_map, decide_eq_true_eq] at h
  have := List.count_le_length (a := true) (l := nodes.map Option.isSome)
  rw [List.length_map] at this
  omega

structure EdgeOkHyp {PP PC M CN NN O APP APC : Type}
    {S : ProofBuilder.Sig PP PC M} (t : ProofBuilder.Tree CN NN O S) (AO : Type)
    (AS : ProofBuilder.Sig APP APC M)
    (prog : ProgramBuilder.Edge M PP APP S.Context S.Query AS.Context AS.Query)
    (aspec : ProofBuilder.Spec AS NN) (actx : AS.ContextStep NN)
    (impl : Directory → List (Option APP) → Prop) [DecidableEq M] where
  ref : PC → List (Option APP) → EnumeratedNetwork.Cryptosystem NN →
    ProofBuilder.AbstractEdge S.ExtraState AS.ExtraState S.ExtraTransition
      AS.ExtraTransition S.Node AS.Node M S.Query AS.Context NN S.Task AS.Task
      AO
  apcall : PC → APC
  ok : ∀ crypto addr codec params,
    ProofBuilder.EdgeOkFor
      ({ ref := ref, cspec := t.spec, aspec := aspec, apcall := apcall,
         prog := prog, ImplParamsOk := impl,
         cContextStep := t.ContextStep, aContextStep := actx } :
        ProofBuilder.Edge NN AO S AS)
      (t.priv crypto) crypto addr codec params

namespace EdgeOkHyp

variable {PP PC M CN NN O APP APC : Type} {S : ProofBuilder.Sig PP PC M}
  {t : ProofBuilder.Tree CN NN O S} {AO : Type}
  {AS : ProofBuilder.Sig APP APC M}
  {prog : ProgramBuilder.Edge M PP APP S.Context S.Query AS.Context AS.Query}
  {aspec : ProofBuilder.Spec AS NN} {actx : AS.ContextStep NN}
  {impl : Directory → List (Option APP) → Prop} [DecidableEq M]

noncomputable def toHyp (h : EdgeOkHyp t AO AS prog aspec actx impl)
    {U : Directory → List (Option PP) → Prop}
    (hU : ∀ dir params, impl dir params →
      U dir (ProofBuilder.mapParams prog.pp params)) :
    EdgeHyp t AO AS prog aspec actx impl U :=
  { ref := h.ref, apcall := h.apcall, implParamsOk := impl,
    from_ := ⟨h.ok, fun _ _ hv => hv, hU⟩ }

noncomputable def ofEdgeAt (ee : ProofBuilder.Edge NN AO S AS)
    (hprog : ee.prog = prog) (haspec : ee.aspec = aspec)
    (hactx : ee.aContextStep = actx) (himpl : ee.ImplParamsOk = impl)
    (hvx : t.spec.vx = ee.cspec.vx)
    (hpar : t.spec.ParamsOk = ee.cspec.ParamsOk)
    (hcctx : t.ContextStep = ee.cContextStep)
    (hok : ∀ crypto addr codec params,
      ProofBuilder.EdgeOkFor ee (t.priv crypto) crypto addr codec params) :
    EdgeOkHyp t AO AS prog aspec actx impl :=
  { ref := ee.ref, apcall := ee.apcall,
    ok := by
      obtain ⟨ref, cspec, aspec', apcall, prog', impl', cctx, actx'⟩ := ee
      have hc : cspec = t.spec := by
        cases cspec
        cases hts : t.spec
        rw [hts] at hvx hpar
        simp only at hvx hpar
        subst hvx hpar
        rfl
      simp only at hprog haspec hactx himpl hcctx
      subst hprog haspec hactx himpl hcctx hc
      exact hok }

end EdgeOkHyp

abbrev ChainPrivate := ChainRestriction.Private ViewPrivate

noncomputable def chainHyp (Nonce : Type) :
    ChainHyp (viewHyp (Nonce := Nonce)) ChainPrivate (Nat × Nat) :=
  EdgeHyp.ofEdge ChainRestriction.proof rfl rfl rfl rfl rfl rfl
    ChainRestriction.LiveClosed.proof_from_final

noncomputable def lsJoin (Nonce : Type) :=
  ProofBuilderAux2.treeFrom2
    (ProofBuilderAux2.treeFrom2 (chainTree (chainHyp Nonce))
      (treeFromLeaf (ChainStateRemoveNetwork.proof (Nonce := Nonce))))
    (treeFromLeaf (RClientsRemoveNetwork.proof (Nonce := Nonce)))

def LsJoinFrom (dir : Directory) :
    List (Option HotStuffLogServiceImplementation.Parameters3) → Prop :=
  ProofBuilder.TreeFrom2ParamsOk
    (ProofBuilder.TreeFrom2ParamsOk (ChainFrom dir) (UIE dir)) (UI dir)

theorem lsJoin_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom LsJoinFrom (lsJoin Nonce) :=
  build_from2
    (build_from2 (chainTree_ok (chainHyp Nonce))
      (build_leaf_from ChainStateRemoveNetwork.proof_from))
    (build_leaf_from RClientsRemoveNetwork.proof_from)

abbrev LsFrom (dir : Directory)
    (p : List (Option HotStuffLogServiceImplementation.ImplParameters)) :
    Prop :=
  UI dir p ∧ Agree ReplicatedLogServiceAPI.Parameters.priv p

theorem lsFrom_children {dir : Directory}
    {params : List (Option HotStuffLogServiceImplementation.ImplParameters)}
    (h : LsFrom dir params) :
    LsJoinFrom dir (ProofBuilder.mapParams
      HotStuffLogServiceImplementation.pp params) := by
  have hu := HotStuffLogServiceImplementation.pp_ui h.1
  refine ⟨⟨⟨hu.1.1, fun i q hq => ?_, ?_⟩, hu.1.2.uie⟩, hu.2⟩
  · simp only [computeParams0_map, mapParams_map, List.map_map,
      Option.map_comp_map] at hq
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    obtain ⟨hs, hi⟩ := h.1.1.1 i a ha
    apply HotStuffLogServiceImplementation.leaderClamp_lt
    have hlt : i < params.length := by
      have hget : params[i]? = some (some a) := ha
      exact (List.getElem?_eq_some_iff.1 hget).1
    have e1 : a.id = i := hi
    have e2 : a.dir.size = params.length := hs
    change a.id < a.dir.size
    rw [e1, e2]
    exact hlt
  · simp only [computeParams0_map, mapParams_map, List.map_map,
      Option.map_comp_map]
    exact consecutiveHonestN_map _
      (consecutive_of_quorum h.1.1.2)

abbrev LsMessage :=
  HotStuffLogServiceImplementation.Message3 ViewMessage
    ChainStateImplementation.Message RClientsImplementation.Message

abbrev LsHyp (Nonce : Type) (A : ReplicationServiceAPI.App) (PL OL : Type) :=
  EdgeOkHyp (lsJoin Nonce) OL (AbstractReplica.LSSig PL LsMessage)
    (HotStuffLogServiceImplementation.edge
      (RSMImplementation.wellformed A.opcodec))
    (AbstractReplicatedLogService.proofSpec
      (RSMImplementation.wellformed A.opcodec))
    AbstractReplicatedLogService.contextStep
    HotStuffLogServiceImplementation.implParamsOk

structure LsEdge (Nonce : Type) (A : ReplicationServiceAPI.App) :
    Type 1 where
  PL : Type
  OL : Type
  ls : LsHyp Nonce A PL OL

variable {Nonce : Type} {A : ReplicationServiceAPI.App} {PL OL : Type}

noncomputable def lsTree (hl : LsHyp Nonce A PL OL) :=
  (hl.toHyp (U := LsJoinFrom) fun _ _ h => lsFrom_children h).tree

theorem lsTree_ok [Nonempty Nonce] (hl : LsHyp Nonce A PL OL) :
    OkFrom (fun dir p => UI dir p ∧
      Agree ReplicatedLogServiceAPI.Parameters.priv p) (lsTree hl) :=
  EdgeHyp.tree_ok _ lsJoin_ok

noncomputable def rsmTree (hl : LsHyp Nonce A PL OL) (init0 : A.Machine) :=
  TopLevel.rsmTreeOf (lsTree hl) A init0

theorem rsmTree_ok [Nonempty Nonce] (hl : LsHyp Nonce A PL OL)
    (init0 : A.Machine) (h1 : Codec.Invertible A.opcodec)
    (h2 : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    OkFrom RSMZChild.EdgeParamsOk (rsmTree hl init0) :=
  TopLevel.rsmTreeOf_ok (lsTree hl) A init0 rfl rfl (lsTree_ok hl) h1 h2

theorem build_eq_rsmTree (hl : LsHyp Nonce A PL OL) (init0 : A.Machine) :
    HotStuffMain.build A init0 =
      ProgramBuilder.build (rsmTree hl init0).prog :=
  rfl

end HotStuffTopLevel
