import Lib4.Top.Trees
import Framework.Linkaux.ProofBuilderZeroExtension
import Lib4.Pbft3.RSMZChild
import Lib4.Replica.Restriction

open Runtime (PublicKey Address)
open ProofBuilder.Params
open Classical

namespace Runtime.Directory.Indexed

noncomputable def ofDirectory (d : Runtime.Directory) : Indexed :=
  { dir := d,
    entries := (d.ranked.map fun k => (k, (d.address? k).get!)).toArray,
    keys_ok := by simp [Function.comp_def],
    addr_ok := by
      intro e he
      simp only [List.mem_map] at he
      obtain ⟨k, hk, rfl⟩ := he
      have hk' : k ∈ d.keys := Runtime.Members.mem_ranked.1 hk
      rw [Runtime.Directory.address?_of_mem hk']
      rfl }

@[simp] theorem ofDirectory_dir (d : Runtime.Directory) :
    (ofDirectory d).dir = d := rfl

@[simp] theorem ofDirectory_size (d : Runtime.Directory) :
    (ofDirectory d).size = d.size := by
  rw [size_eq, ofDirectory_dir]

end Runtime.Directory.Indexed

namespace Lib4Admissible

noncomputable def allHonest {P : Type} (d : Runtime.Directory)
    (mk : Runtime.Directory.Indexed → Nat → P) : List (Option P) :=
  List.ofFn (n := d.size) fun i => some (mk (Runtime.Directory.Indexed.ofDirectory d) i)

theorem allHonest_length {P : Type} (d : Runtime.Directory)
    (mk : Runtime.Directory.Indexed → Nat → P) : (allHonest d mk).length = d.size := by
  simp [allHonest]

theorem honestNode_allHonest {P : Type} (d : Runtime.Directory)
    (mk : Runtime.Directory.Indexed → Nat → P) {i : Nat} {p : P}
    (h : HonestNode (allHonest d mk) i p) :
    i < d.size ∧ p = mk (Runtime.Directory.Indexed.ofDirectory d) i := by
  simp only [HonestNode, allHonest, List.getElem?_ofFn] at h
  by_cases hi : i < d.size
  · rw [dite_eq_left hi] at h
    exact ⟨hi, (Option.some.inj (Option.some.inj h)).symm⟩
  · rw [dite_eq_right hi] at h
    cases h

theorem honestQuorum_allHonest {P : Type} (d : Runtime.Directory)
    (mk : Runtime.Directory.Indexed → Nat → P) (hd : 0 < d.size) :
    HonestQuorum (allHonest d mk) := by
  unfold HonestQuorum
  have hall : EnumeratedNetwork.honestNodes (allHonest d mk) =
      List.replicate d.size true := by
    apply List.ext_getElem
    · simp [EnumeratedNetwork.honestNodes, allHonest]
    · intro i h1 h2
      simp [EnumeratedNetwork.honestNodes, allHonest]
  rw [hall]
  simp only [List.length_replicate, Partition.count, List.count_replicate,
    beq_self_eq_true, ↓reduceIte, Quorum.supermajority, decide_eq_true_eq]
  omega

theorem ui_allHonest {P : Type} [Ids P] (d : Runtime.Directory)
    (mk : Runtime.Directory.Indexed → Nat → P) (hd : 0 < d.size)
    (hdir : ∀ v i, Ids.dir (mk v i) = v) (hid : ∀ v i, Ids.id (mk v i) = i) :
    UI d (allHonest d mk) := by
  refine ⟨⟨fun i p hp => ?_, honestQuorum_allHonest d mk hd⟩, fun i p hp => ?_⟩
  · obtain ⟨hi, rfl⟩ := honestNode_allHonest d mk hp
    simp [Ids.size, hdir, hid, allHonest_length]
  · obtain ⟨-, rfl⟩ := honestNode_allHonest d mk hp
    simp [hdir]

theorem agree_allHonest {P Pub : Type} (d : Runtime.Directory)
    (mk : Runtime.Directory.Indexed → Nat → P) (toPublic : P → Pub) (pub : Pub)
    (h : ∀ v i, toPublic (mk v i) = pub) : Agree toPublic (allHonest d mk) := by
  refine ⟨pub, fun i p hp => ?_⟩
  obtain ⟨-, rfl⟩ := honestNode_allHonest d mk hp
  exact h _ _

theorem exists_directory (K : Finset PublicKey) :
    ∃ D : Runtime.Directory, K ⊆ D.keys ∧ 0 < D.size := by
  refine ⟨ProofBuilderZeroExtension.directoryOf (insert default K), ?_, ?_⟩
  · exact Finset.subset_insert _ _
  · show 0 < (insert default K).card
    exact Finset.card_pos.2 ⟨default, Finset.mem_insert_self _ _⟩

theorem allHonest_map {P Q : Type} (d : Runtime.Directory)
    (mk : Runtime.Directory.Indexed → Nat → P) (f : P → Q) :
    (allHonest d mk).map (Option.map f) = allHonest d (fun v i => f (mk v i)) := by
  simp [allHonest, List.map_ofFn, Function.comp_def]

end Lib4Admissible

namespace TopLevel

open ProofBuilderImplementation

noncomputable def stackTreeOf {Nonce CN O P1 LM : Type}
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine) :=
  ProofBuilderAux2.treeFrom2 ls
    (treeFromLeaf (ExecutorRemoveNetwork.proof (Nonce := Nonce) A init0))

theorem stackTreeOf_ok {Nonce CN O P1 LM : Type} [Nonempty Nonce] [DecidableEq LM]
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine)
    (hls : OkFrom (fun dir p => UI dir p ∧
      Agree ReplicatedLogServiceAPI.Parameters.priv p) ls) :
    OkFrom (fun dir => ProofBuilder.TreeFrom2ParamsOk
        (fun p => UI dir p ∧ Agree ReplicatedLogServiceAPI.Parameters.priv p)
        ExecutorImplementation.implParamsOk)
      (stackTreeOf ls A init0) :=
  build_from2 hls (build_leaf_from (ExecutorRemoveNetwork.proof_from A init0))

noncomputable def stackTree {Nonce : Type} (A : ReplicationServiceAPI.App)
    (init0 : A.Machine) :=
  stackTreeOf (lsTree (Nonce := Nonce) A) A init0

theorem stackTree_ok {Nonce : Type} [Nonempty Nonce]
    (A : ReplicationServiceAPI.App) (init0 : A.Machine) :
    OkFrom (fun dir => ProofBuilder.TreeFrom2ParamsOk
        (fun p => UI dir p ∧ Agree ReplicatedLogServiceAPI.Parameters.priv p)
        ExecutorImplementation.implParamsOk)
      (stackTree (Nonce := Nonce) A init0) :=
  stackTreeOf_ok _ A init0 (lsTree_ok A)

noncomputable def stackRecord {Machine : Type} (init0 : Machine)
    (v : Runtime.Directory.Indexed) (i : Nat) :
    ReplicatedLogServiceImplementation.ImplParameters × ExecutorAPI.Parameters Machine :=
  ({ dir := v, priv := { leader := 0, cduration := 0, vduration := 0,
                         ppspeculate := 0 },
      capacity := 0, allotment := 0, period := 0, window := 0, issuers := v.size,
      id := i },
    { init := init0, allotment := 0, dir := v, size := v.size, id := i })

noncomputable def replicaTreeOf {Nonce CN O P1 LM : Type}
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine) :=
  treeAddEdge (stackTreeOf ls A init0) (ReplicaRestriction.proof A init0)

theorem replicaTreeOf_ok {Nonce CN O P1 LM : Type} [Nonempty Nonce] [DecidableEq LM]
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine)
    (hspec : ls.spec = AbstractReplicatedLogService.proofSpec
      (RSMImplementation.wellformed A.opcodec))
    (hcs : ls.ContextStep = AbstractReplicatedLogService.contextStep)
    (hls : OkFrom (fun dir p => UI dir p ∧
      Agree ReplicatedLogServiceAPI.Parameters.priv p) ls)
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    OkFrom (fun dir p => ProofBuilder.TreeFrom2ParamsOk
        (fun p => UI dir p ∧ Agree ReplicatedLogServiceAPI.Parameters.priv p)
        ExecutorImplementation.implParamsOk p ∧ ReplicaRestriction.SizesAgree p)
      (replicaTreeOf ls A init0) := by
  have hs := stackTreeOf_ok ls A init0 hls
  obtain ⟨prog, spec, priv, ref, ipo, cstep⟩ := ls
  dsimp only at hspec hcs
  subst hspec hcs
  exact build_edge_from hs
    ⟨ReplicaRestriction.proof_ok A init0 hcod, fun _ _ h => h.2,
      fun _ _ h => by erw [ReplicaRestriction.mapParams_pp]; exact h.1⟩ rfl rfl rfl

theorem replicaTreeOf_admissible {Nonce CN O P1 LM : Type} [Nonempty Nonce]
    [DecidableEq LM]
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine)
    (hls : OkFrom (fun dir p => UI dir p ∧
      Agree ReplicatedLogServiceAPI.Parameters.priv p) ls) :
    ProofBuilderZeroExtension.Admissible (replicaTreeOf ls A init0) := by
  intro K
  obtain ⟨D, hK, hD⟩ := Lib4Admissible.exists_directory K
  let mk := stackRecord init0
  refine ⟨D, Lib4Admissible.allHonest D mk, hK, ?_, fun i p hp => ?_, ?_⟩
  · show ProofBuilder.TreeFrom2ParamsOk _ _ _
    unfold ProofBuilder.TreeFrom2ParamsOk
    rw [ProofBuilder.Params.computeParams0_map, ProofBuilder.Params.computeParams1_map,
      Lib4Admissible.allHonest_map, Lib4Admissible.allHonest_map]
    refine ⟨⟨(mk (Runtime.Directory.Indexed.ofDirectory D) 0).1.toPublicParameters,
      fun i p hp => ?_⟩, ?_⟩
    · obtain ⟨-, rfl⟩ := Lib4Admissible.honestNode_allHonest D _ hp
      rfl
    refine ⟨(mk (Runtime.Directory.Indexed.ofDirectory D) 0).2.toPublicParameters,
      fun i p hp => ?_⟩
    obtain ⟨-, rfl⟩ := Lib4Admissible.honestNode_allHonest D _ hp
    rfl
  · obtain ⟨hi, rfl⟩ := Lib4Admissible.honestNode_allHonest D _ hp
    refine ⟨rfl, ?_⟩
    show i < (Runtime.Directory.Indexed.ofDirectory D).size
    rw [Runtime.Directory.Indexed.ofDirectory_size]
    exact hi
  · erw [ReplicaRestriction.mapParams_pp]
    apply (stackTreeOf_ok ls A init0 hls).2
    unfold ProofBuilder.TreeFrom2ParamsOk
    rw [ProofBuilder.Params.computeParams0_map, ProofBuilder.Params.computeParams1_map,
      Lib4Admissible.allHonest_map, Lib4Admissible.allHonest_map]
    refine ⟨⟨Lib4Admissible.ui_allHonest D _ hD (fun _ _ => rfl) (fun _ _ => rfl),
      Lib4Admissible.agree_allHonest D _ _ _ (fun _ _ => rfl)⟩, ?_⟩
    intro i p hp
    obtain ⟨hi, rfl⟩ := Lib4Admissible.honestNode_allHonest D _ hp
    exact ⟨(Runtime.Directory.Indexed.ofDirectory_size D).trans
      (Lib4Admissible.allHonest_length D _).symm, rfl⟩

noncomputable def zStackTreeOf {Nonce CN O P1 LM : Type}
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine) :=
  ProofBuilderZeroExtension.zeroExtend (replicaTreeOf ls A init0)

theorem zStackTreeOf_ok {Nonce CN O P1 LM : Type} [Nonempty Nonce] [DecidableEq LM]
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine)
    (hspec : ls.spec = AbstractReplicatedLogService.proofSpec
      (RSMImplementation.wellformed A.opcodec))
    (hcs : ls.ContextStep = AbstractReplicatedLogService.contextStep)
    (hls : OkFrom (fun dir p => UI dir p ∧
      Agree ReplicatedLogServiceAPI.Parameters.priv p) ls)
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    OkFrom (ProofBuilderZeroExtension.ImplParamsOk (replicaTreeOf ls A init0))
      (zStackTreeOf ls A init0) :=
  ⟨ProofBuilderZeroExtension.build_zeroExtend _
      (replicaTreeOf_ok ls A init0 hspec hcs hls hcod).1
      (replicaTreeOf_admissible ls A init0 hls), fun _ _ h => h⟩

theorem zStackOkOf_implParamsOk {Nonce CN O P1 LM : Type} [Nonempty Nonce]
    [DecidableEq LM]
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine)
    (hls : OkFrom (fun dir p => UI dir p ∧
      Agree ReplicatedLogServiceAPI.Parameters.priv p) ls)
    (dir : Runtime.Directory)
    (q : List (Option (RSMZChild.ZRecord A.Machine))) (h : RSMZChild.ZStackOk dir q) :
    ProofBuilderZeroExtension.ImplParamsOk (replicaTreeOf ls A init0) dir q := by
  obtain ⟨h1, h2, ha, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, ha, h3, h4, h6, by
    erw [ReplicaRestriction.mapParams_pp]; exact (stackTreeOf_ok ls A init0 hls).2 _ _ h5⟩

noncomputable def replicaTree {Nonce : Type} (A : ReplicationServiceAPI.App)
    (init0 : A.Machine) :=
  replicaTreeOf (lsTree (Nonce := Nonce) A) A init0

theorem replicaTree_ok {Nonce : Type} [Nonempty Nonce]
    (A : ReplicationServiceAPI.App) (init0 : A.Machine)
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    OkFrom (fun dir p => ProofBuilder.TreeFrom2ParamsOk
        (fun p => UI dir p ∧ Agree ReplicatedLogServiceAPI.Parameters.priv p)
        ExecutorImplementation.implParamsOk p ∧ ReplicaRestriction.SizesAgree p)
      (replicaTree (Nonce := Nonce) A init0) :=
  replicaTreeOf_ok _ A init0 rfl rfl (lsTree_ok A) hcod

theorem replicaTree_admissible {Nonce : Type} [Nonempty Nonce]
    (A : ReplicationServiceAPI.App) (init0 : A.Machine) :
    ProofBuilderZeroExtension.Admissible (replicaTree (Nonce := Nonce) A init0) :=
  replicaTreeOf_admissible _ A init0 (lsTree_ok A)

noncomputable def zStackTree {Nonce : Type} (A : ReplicationServiceAPI.App)
    (init0 : A.Machine) :=
  zStackTreeOf (lsTree (Nonce := Nonce) A) A init0

theorem zStackTree_ok {Nonce : Type} [Nonempty Nonce]
    (A : ReplicationServiceAPI.App) (init0 : A.Machine)
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    OkFrom (ProofBuilderZeroExtension.ImplParamsOk
        (replicaTree (Nonce := Nonce) A init0))
      (zStackTree (Nonce := Nonce) A init0) :=
  zStackTreeOf_ok _ A init0 rfl rfl (lsTree_ok A) hcod

theorem zStackOk_implParamsOk {Nonce : Type} [Nonempty Nonce]
    (A : ReplicationServiceAPI.App) (init0 : A.Machine) (dir : Runtime.Directory)
    (q : List (Option (RSMZChild.ZRecord A.Machine))) (h : RSMZChild.ZStackOk dir q) :
    ProofBuilderZeroExtension.ImplParamsOk (replicaTree (Nonce := Nonce) A init0)
      dir q :=
  zStackOkOf_implParamsOk _ A init0 (lsTree_ok A) dir q h

end TopLevel
