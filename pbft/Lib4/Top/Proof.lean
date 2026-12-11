import Framework.Link.ParamsProof
import Lib4.Top.Spec
import Lib4.Top.RsmTree
import Lib4.PaytopDirect
import Lib4.Pbft3.BroadcastMain
import Lib4.Pbft3.OptionalBroadcastMain
import Lib4.Pbft3.RSMMain

open Classical

namespace TopLevel

theorem ranked_eq_of (d : Runtime.Directory.Indexed) {α : Type}
    (kp : Runtime.PublicKey → Option α) (l : List (Option α))
    (hl : l.length = d.entries.size)
    (h : ∀ i (hi : i < d.entries.size) (hi' : i < l.length),
      kp (d.entries[i]'hi).1 = l[i]'hi') :
    Network.Params.ranked d.dir kp = l := by
  apply List.ext_getElem (by simp [Network.Params.ranked, d.length_ranked, hl])
  intro i h1 h2
  have hi : i < d.entries.size := hl ▸ h2
  simp only [Network.Params.ranked, List.getElem_map]
  rw [d.getElem_ranked i hi]
  exact h i hi h2

def rankedRecords {α : Type} (dir : Runtime.Directory.Indexed)
    (honest : Runtime.PublicKey → Bool) (rec : Nat → α) : List (Option α) :=
  Dafny.Seq.gen dir.size (fun (id : Fin dir.size) =>
    if honest (dir.key! id) then some (rec id) else none)

@[simp] theorem rankedRecords_length {α : Type}
    (dir : Runtime.Directory.Indexed)
    (honest : Runtime.PublicKey → Bool) (rec : Nat → α) :
    (rankedRecords dir honest rec).length = dir.size := by
  simp [rankedRecords]

theorem rankedRecords_getElem! {α : Type} (dir : Runtime.Directory.Indexed)
    (honest : Runtime.PublicKey → Bool) (rec : Nat → α) {i : Nat}
    (hi : i < dir.size) : (rankedRecords dir honest rec)[i]! =
      if honest (dir.key! i) then some (rec i) else none := by
  rw [getElem!_pos _ i (by simpa using hi)]
  simp [rankedRecords]

theorem rankedRecords_honest {α : Type} {dir : Runtime.Directory.Indexed}
    {honest : Runtime.PublicKey → Bool} {rec : Nat → α} {j : Nat} {p : α}
    (hp : HonestNode (rankedRecords dir honest rec) j p) :
    p = rec j ∧ j < dir.size ∧ honest (dir.key! j) = true := by
  have hj : j < dir.size := by simpa using hp.lt
  have e := honestNode_iff_getElem!.1 hp
  rw [rankedRecords_getElem! dir honest rec hj] at e
  by_cases hb : honest (dir.key! j) = true
  · simp only [hb, ↓reduceIte, Option.some.injEq] at e
    exact ⟨e.symm, hj, hb⟩
  · simp [hb] at e

theorem rankedRecords_isSome {α : Type} (dir : Runtime.Directory.Indexed)
    (honest : Runtime.PublicKey → Bool) (rec : Nat → α) {j : Nat}
    (hj : j < dir.size) :
    (rankedRecords dir honest rec)[j]!.isSome = honest (dir.key! j) := by
  rw [rankedRecords_getElem! dir honest rec hj]
  split <;> simp_all

theorem honestNodes_rankedRecords {α : Type} (dir : Runtime.Directory.Indexed)
    (honest : Runtime.PublicKey → Bool) (rec : Nat → α) :
    EnumeratedNetwork.honestNodes (rankedRecords dir honest rec) =
      dir.dir.ranked.map honest := by
  apply List.ext_getElem
  · simp [EnumeratedNetwork.honestNodes, Runtime.Directory.Indexed.size,
      dir.length_ranked]
  · intro i h1 h2
    have hi : i < dir.entries.size := by
      simpa [EnumeratedNetwork.honestNodes, Runtime.Directory.Indexed.size]
        using h1
    have hs : i < dir.size := hi
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
    rw [dir.getElem_ranked i hi]
    have e := rankedRecords_isSome dir honest rec hs
    rw [getElem!_pos _ i (by simpa using hs)] at e
    rw [e]
    simp only [Runtime.Directory.Indexed.key!, getElem!_pos dir.entries i hi]

theorem honestQuorum_rankedRecords {α : Type} (dir : Runtime.Directory.Indexed)
    (honest : Runtime.PublicKey → Bool) (rec : Nat → α)
    (h : Quorum.supermajority dir.size
      (Partition.count (dir.dir.ranked.map honest)) = true) :
    ProofBuilder.Params.HonestQuorum (rankedRecords dir honest rec) := by
  unfold ProofBuilder.Params.HonestQuorum
  rw [honestNodes_rankedRecords, List.length_map, dir.length_ranked]
  exact h

theorem ranked_mask_eq {α : Type} (dir : Runtime.Directory.Indexed)
    (honest : Runtime.PublicKey → Bool) (rec : Nat → α)
    (mk : Runtime.PublicKey → Option α) (hmk : ∀ i (hi : i < dir.entries.size),
      mk (dir.entries[i]'hi).1 = some (rec i)) :
    Network.Params.ranked dir.dir (Network.Params.mask honest mk) =
      rankedRecords dir honest rec := by
  apply ranked_eq_of
  · simp [Runtime.Directory.Indexed.size]
  · intro i hi hi'
    simp [Network.Params.mask, rankedRecords, hmk i hi,
      Runtime.Directory.Indexed.key!, getElem!_pos dir.entries i hi]

theorem keyedPublicAt_mask {APP Pub : Type} (toPublic : APP → Pub) (pub : Pub)
    (honest : Runtime.PublicKey → Bool)
    (records : Runtime.PublicKey → Option APP)
    (h : ProofBuilder.Params.KeyedPublicAt toPublic pub records) :
    ProofBuilder.Params.KeyedPublicAt toPublic pub
      (Network.Params.mask honest records) := by
  intro k p hp
  unfold Network.Params.mask at hp
  split at hp
  · exact h k p hp
  · cases hp

def obRecord (d : OptionalBroadcastMain.Config OptionalBroadcastMain.PrivConfig)
    (id : Nat) : OptionalBroadcastImplementation.ImplParameters :=
  { dir := d.directory, client := d.client,
    priv :=
      { leader := d.priv.leader, cduration := d.priv.cduration,
         vduration := d.priv.vduration },
    id := id }

abbrev obParams
    (d : OptionalBroadcastMain.Config OptionalBroadcastMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) :
    List (Option OptionalBroadcastMain.Parameters) :=
  rankedRecords d.directory honest (obRecord d)

theorem obParams_ranked
    (d : OptionalBroadcastMain.Config OptionalBroadcastMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) : Network.Params.ranked d.directory.dir
      (Network.Params.mask honest (OptionalBroadcastMain.makeRecord d)) =
      obParams d honest :=
  ranked_mask_eq _ _ _ _ fun i hi => by
    simp [OptionalBroadcastMain.makeRecord, obRecord,
      Runtime.Directory.Indexed.idOfKey?_getElem d.directory i hi]

def bRecord (d : BroadcastMain.Config BroadcastMain.PrivConfig) (id : Nat) :
    BroadcastImplementation.ImplParameters :=
  { dir := d.directory, client := d.client,
    priv :=
      { leader := d.priv.leader, cduration := d.priv.cduration,
         vduration := d.priv.vduration },
    id := id }

abbrev bParams (d : BroadcastMain.Config BroadcastMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) :
    List (Option BroadcastMain.Parameters) :=
  rankedRecords d.directory honest (bRecord d)

theorem bParams_ranked (d : BroadcastMain.Config BroadcastMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) : Network.Params.ranked d.directory.dir
      (Network.Params.mask honest (BroadcastMain.makeRecord d)) =
      bParams d honest :=
  ranked_mask_eq _ _ _ _ fun i hi => by
    simp [BroadcastMain.makeRecord, bRecord,
      Runtime.Directory.Indexed.idOfKey?_getElem d.directory i hi]

def rsmRecord {Machine : Type} (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (id : Nat) : RSMImplementation.ImplParameters Machine :=
  { dir := d.directory,
    priv := { leader := d.priv.leader, cduration := d.priv.cduration,
               vduration := d.priv.vduration,
              capacity := d.priv.capacity, allotment :=
                d.priv.allotment, period := d.priv.period,
              window := d.priv.window,
              ppspeculate := d.priv.ppspeculate, maxBatch :=
                d.priv.maxBatch, replicas := d.replicas },
    init := d.init,
    id := id }

abbrev rsmParams {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) :
    List (Option (RSMMain.Parameters Machine)) :=
  rankedRecords d.directory honest (rsmRecord d)

theorem rsmParams_ranked {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) : Network.Params.ranked d.directory.dir
      (Network.Params.mask honest (RSMMain.makeRecord d)) =
        rsmParams d honest :=
  ranked_mask_eq _ _ _ _ fun i hi => by
    simp [RSMMain.makeRecord, rsmRecord,
      Runtime.Directory.Indexed.idOfKey?_getElem d.directory i hi]

theorem rsm_makeRecord_some {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    {k : Runtime.PublicKey} {p : RSMMain.Parameters Machine}
    (hp : RSMMain.makeRecord d k = some p) : ∃ id, p = rsmRecord d id := by
  unfold RSMMain.makeRecord at hp
  split at hp
  · exact ⟨_, (Option.some_injective _ hp).symm⟩
  · cases hp

section replicas
open ZeroExtensionRanks

theorem checkReplicas_sub {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (hc : RSMMain.checkReplicas d = true) : Sub d.replicas.dir d.directory.dir ∧
      AddrSub d.replicas.dir d.directory.dir := by
  simp only [RSMMain.checkReplicas, Bool.and_eq_true, Array.all_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨hc, -⟩ := hc
  have key : ∀ k ∈ d.replicas.dir.keys,
      d.directory.dir.address? k = d.replicas.dir.address? k ∧
        (d.directory.dir.address? k).isSome := by
    intro k hk
    have hk' : k ∈ d.replicas.entries.toList.map Prod.fst := by
      rw [d.replicas.keys_ok]; exact Runtime.Members.mem_ranked.2 hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk'
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 he)
    have h1 := hc i hi
    have h2 := d.replicas.addr_ok _ he
    rw [h1, h2]; simp
  refine ⟨⟨fun k hk => ?_⟩, fun k hk => (key k hk).1.symm⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (key k hk).2
  exact Runtime.Directory.mem_of_address?_eq_some ha

theorem card_members {D R : Runtime.Directory} (hs : Sub R D) {n : Nat}
    (hn : n = R.size) (h : Nat → Bool) :
    (Finset.univ.filter fun i : Fin n => h (toFull D R i) = true).card =
      ((Finset.range D.size).filter fun j =>
        (toMember D R j).isSome = true ∧ h j = true).card := by
  subst hn
  apply Finset.card_bij (fun (i : Fin R.size) _ => toFull D R i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨toFull_lt hs i.2, by rw [toMember_toFull hs i.2]; rfl, hi⟩
  · intro i _ i' _ he
    exact Fin.ext (toFull_inj hs i.2 i'.2 he)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨_, hv, hh⟩ := hj
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hv
    obtain ⟨hi1, -, he⟩ := toMember_some hi
    exact ⟨⟨i, hi1⟩, by simp [he, hh], he⟩

theorem replicaIds_filter {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (h : Nat → Bool) : (RSMMain.replicaIds d).filter (fun i => h i = true) =
      (Finset.range d.directory.dir.size).filter (fun j =>
        (toMember d.directory.dir d.replicas.dir j).isSome = true ∧
          h j = true) := by
  unfold RSMMain.replicaIds
  rw [Finset.filter_filter, Runtime.Directory.Indexed.size_eq]
  apply Finset.filter_congr
  intro j hj
  rw [RSMReplicas.idOfKey?_key! d.directory d.replicas
    (by rw [Runtime.Directory.Indexed.size_eq]; exact Finset.mem_range.1 hj)]

theorem environment_members {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) (hadm : RSMMain.Environment d honest)
    (hs : Sub d.replicas.dir d.directory.dir) :
    Quorum.supermajority d.replicas.size
      (Finset.univ.filter fun i : Fin d.replicas.size =>
        honest (d.directory.key! (toFull d.directory.dir d.replicas.dir i)) =
          true).card = true := by
  have hall := replicaIds_filter d (fun _ => true)
  have hh := replicaIds_filter d (fun i => honest (d.directory.key! i))
  simp only [Finset.filter_true, and_true] at hall
  unfold RSMMain.Environment at hadm
  rw [hh, ← card_members hs (Runtime.Directory.Indexed.size_eq _)
    (fun i => honest (d.directory.key! i))] at hadm
  have hc :=
      card_members hs (Runtime.Directory.Indexed.size_eq _) (fun _ => true)
  simp only [and_true] at hc
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ,
    Fintype.card_fin] at hc
  rw [hall, ← hc] at hadm
  exact hadm

theorem rsmParams_replicaQuorum {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) (hadm : RSMMain.Environment d honest)
    (hs : Sub d.replicas.dir d.directory.dir ∧
      AddrSub d.replicas.dir d.directory.dir) :
    RSMZChild.ReplicaQuorum d.directory.dir (rsmParams d honest) := by
  intro i a ha
  rw [(rankedRecords_honest ha).1]
  refine ⟨hs.1, hs.2, ?_⟩
  show Quorum.supermajority d.replicas.size
    (Partition.count (Dafny.Seq.gen d.replicas.size fun r =>
      (rsmParams d honest)[toFull d.directory.dir d.replicas.dir
          r.1]!.isSome)) =
      true
  rw [ZeroExtensionLift.count_gen_eq_card]
  have hcongr : (Finset.univ.filter fun r : Fin d.replicas.size =>
      (rsmParams d honest)[toFull d.directory.dir d.replicas.dir r.1]!.isSome =
        true) =
      (Finset.univ.filter fun r : Fin d.replicas.size =>
        honest (d.directory.key! (toFull d.directory.dir d.replicas.dir r)) =
          true) := by
    apply Finset.filter_congr
    intro r _
    have hr : r.1 < d.replicas.dir.size :=
      r.2.trans_eq (Runtime.Directory.Indexed.size_eq d.replicas)
    rw [rankedRecords_isSome _ _ _ (by
      rw [Runtime.Directory.Indexed.size_eq d.directory]
      exact toFull_lt hs.1 hr)]
  rw [hcongr]
  exact environment_members d honest hadm hs.1

theorem rsmParams_existsHonest {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) (hadm : RSMMain.Environment d honest) :
    ProofBuilder.Params.ExistsHonest (rsmParams d honest) := by
  have hpos : 0 < ((RSMMain.replicaIds d).filter
      (fun i => honest (d.directory.key! i) = true)).card := by
    have h := hadm
    unfold RSMMain.Environment Quorum.supermajority at h
    simp only [decide_eq_true_eq] at h
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
  have hlt : i < d.directory.size :=
    Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).1
  have hs : (rsmParams d honest)[i]!.isSome = true := by
    rw [rankedRecords_isSome _ _ _ hlt]; exact (Finset.mem_filter.1 hi).2
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨i, p, honestNode_iff_getElem!.2 hp⟩

end replicas

theorem makeParameters_ok
    (d : OptionalBroadcastMain.Config OptionalBroadcastMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) : ProofBuilder.Params.PublicAt
      OptionalBroadcastAPI.Parameters.toPublicParameters
      { client := d.client } (obParams d honest) ∧
    ProofBuilder.Params.PublicAt OptionalBroadcastAPI.Parameters.priv
      { leader := d.priv.leader, cduration := d.priv.cduration, vduration :=
          d.priv.vduration }
      (obParams d honest) :=
  ⟨fun _ _ hp => by rw [(rankedRecords_honest hp).1]; rfl,
    fun _ _ hp => by rw [(rankedRecords_honest hp).1]; rfl⟩

theorem makeParameters_keyed
    (d : OptionalBroadcastMain.Config OptionalBroadcastMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) : ProofBuilder.Params.KeyedPublicAt
      OptionalBroadcastAPI.Parameters.toPublicParameters { client := d.client }
      (Network.Params.mask honest (OptionalBroadcastMain.makeRecord d)) := by
  apply keyedPublicAt_mask
  intro k p hp
  unfold OptionalBroadcastMain.makeRecord at hp
  split at hp
  · rw [← Option.some_injective _ hp]
  · cases hp

theorem makeParameters_implParamsOk
    (d : OptionalBroadcastMain.Config OptionalBroadcastMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool)
    (hadm : OptionalBroadcastMain.Environment d honest)
    (hc : OptionalBroadcastMain.checkParameters d = true) :
    let rparams := Network.Params.ranked d.directory.dir
      (Network.Params.mask honest (OptionalBroadcastMain.makeRecord d))
    OptionalBroadcastImplementation.implParamsOk rparams ∧
      ProofBuilder.Params.HonestQuorum rparams ∧
      ProofBuilder.Params.DirectoryAt OptionalBroadcastAPI.Parameters.dir
        d.directory.dir rparams ∧
      OptionalBroadcastImplementation.NamedNodes rparams := by
  intro rparams
  have hr : rparams = obParams d honest := obParams_ranked d honest
  rw [hr]
  have hsup : ProofBuilder.Params.HonestQuorum (obParams d honest) :=
    honestQuorum_rankedRecords _ _ _ hadm
  simp only [OptionalBroadcastMain.checkParameters, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  refine ⟨⟨fun j p hp => ?_, ProofBuilder.Params.HonestQuorum.exists hsup, _,
    (makeParameters_ok d honest).2⟩, hsup,
      fun j p hp => by rw [(rankedRecords_honest hp).1]; rfl,
      fun j p hp => ?_⟩
  · obtain ⟨rfl, -, -⟩ := rankedRecords_honest hp
    exact ⟨by simp [OptionalBroadcastAPI.Parameters.size, obRecord], rfl⟩
  · obtain ⟨rfl, -, -⟩ := rankedRecords_honest hp
    simpa [OptionalBroadcastAPI.Parameters.size, obRecord] using hc

theorem topLevel_proof : TopLevelTheorem := by
  intro Nonce _
  let obt := obTree (Nonce := Nonce)
  exact ⟨_, _, ProofBuilderImplementation.treeToTopLevel obt
      OptionalBroadcastMain.Environment
      OptionalBroadcastMain.checkParameters OptionalBroadcastMain.makeRecord
      (fun d => d.directory.dir)
      (fun d => { client := d.client }),
    rfl, rfl,
    ProofBuilderImplementation.establish_topLevelStatement obt
      OptionalBroadcastMain.Environment
      OptionalBroadcastMain.checkParameters OptionalBroadcastMain.makeRecord
      (fun d => d.directory.dir)
      (fun d => { client := d.client }) obTree_ok.1
      (fun _ pub _ h _ => ⟨pub, h⟩)
      (fun d honest hadm hc => ⟨makeParameters_keyed d honest,
        obTree_ok.2 _ _ (makeParameters_implParamsOk d honest hadm hc)⟩) rfl,
    rfl, rfl, rfl⟩

theorem broadcast_makeParameters_ok
    (d : BroadcastMain.Config BroadcastMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) : ProofBuilder.Params.PublicAt
      BroadcastAPI.Parameters.toPublicParameters
      { client := d.client } (bParams d honest) ∧
    ProofBuilder.Params.PublicAt BroadcastAPI.Parameters.priv
      { leader := d.priv.leader, cduration := d.priv.cduration, vduration :=
          d.priv.vduration }
      (bParams d honest) :=
  ⟨fun _ _ hp => by rw [(rankedRecords_honest hp).1]; rfl,
    fun _ _ hp => by rw [(rankedRecords_honest hp).1]; rfl⟩

theorem broadcast_makeParameters_keyed
    (d : BroadcastMain.Config BroadcastMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) : ProofBuilder.Params.KeyedPublicAt
      BroadcastAPI.Parameters.toPublicParameters { client := d.client }
      (Network.Params.mask honest (BroadcastMain.makeRecord d)) := by
  apply keyedPublicAt_mask
  intro k p hp
  unfold BroadcastMain.makeRecord at hp
  split at hp
  · rw [← Option.some_injective _ hp]
  · cases hp

theorem broadcast_makeParameters_implParamsOk
    (d : BroadcastMain.Config BroadcastMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool)
    (hadm : BroadcastMain.Environment d honest)
    (hc : BroadcastMain.checkParameters d = true) :
    let rparams := Network.Params.ranked d.directory.dir
      (Network.Params.mask honest (BroadcastMain.makeRecord d))
    BroadcastImplementation.implParamsOk rparams ∧
      ProofBuilder.Params.HonestQuorum rparams ∧
      ProofBuilder.Params.DirectoryAt BroadcastAPI.Parameters.dir
        d.directory.dir rparams ∧
      BroadcastImplementation.NamedNodes rparams := by
  intro rparams
  have hr : rparams = bParams d honest := bParams_ranked d honest
  rw [hr]
  have hsup : ProofBuilder.Params.HonestQuorum (bParams d honest) :=
    honestQuorum_rankedRecords _ _ _ hadm
  simp only [BroadcastMain.checkParameters, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  refine ⟨⟨fun j p hp => ?_, ProofBuilder.Params.HonestQuorum.exists hsup, _,
    (broadcast_makeParameters_ok d honest).2⟩, hsup,
      fun j p hp => by rw [(rankedRecords_honest hp).1]; rfl,
      fun j p hp => ?_⟩
  · obtain ⟨rfl, -, -⟩ := rankedRecords_honest hp
    exact ⟨by simp [BroadcastAPI.Parameters.size, bRecord], rfl⟩
  · obtain ⟨rfl, -, -⟩ := rankedRecords_honest hp
    simpa [BroadcastAPI.Parameters.size, bRecord] using hc

theorem broadcast_topLevel_proof : BroadcastTopLevelTheorem := by
  intro Nonce _
  let bt := bTree (Nonce := Nonce)
  exact ⟨_, _,
    ProofBuilderImplementation.treeToTopLevel bt BroadcastMain.Environment
      BroadcastMain.checkParameters BroadcastMain.makeRecord
      (fun d => d.directory.dir)
      (fun d => { client := d.client }),
    rfl, rfl,
    ProofBuilderImplementation.establish_topLevelStatement bt
      BroadcastMain.Environment
      BroadcastMain.checkParameters BroadcastMain.makeRecord
      (fun d => d.directory.dir)
      (fun d => { client := d.client }) bTree_ok.1
      (fun _ pub _ h _ => ⟨pub, h⟩)
      (fun d honest hadm hc => ⟨broadcast_makeParameters_keyed d honest,
        bTree_ok.2 _ _
          (broadcast_makeParameters_implParamsOk d honest hadm hc)⟩) rfl,
    rfl, rfl, rfl⟩

def RSMTreeOkStatement {Nonce : Type} (A : ReplicationServiceAPI.App)
    (init0 : A.Machine) : Prop :=
  ProofBuilderImplementation.Ok (rsmTree0 (Nonce := Nonce) A init0) ∧
  (∀ dir params, RSMZChild.EdgeParamsOk dir params →
    (rsmTree (Nonce := Nonce) A init0).ImplParamsOk dir params) ∧
  ProofBuilderImplementation.Ok (rsmTree (Nonce := Nonce) A init0) ∧
  RSMMain.treeBuild A init0 =
    ProgramBuilder.build (rsmTree (Nonce := Nonce) A init0).prog

theorem rsm_tree_ok {Nonce : Type} (A : ReplicationServiceAPI.App)
    [Nonempty Nonce] (init0 : A.Machine)
    (h : Codec.Invertible A.opcodec)
    (h' : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    RSMTreeOkStatement (Nonce := Nonce) A init0 :=
  ⟨(rsmTree0_ok A init0 h').1, (rsmTree_ok A init0 h h').2,
      (rsmTree_ok A init0 h h').1, rfl⟩

theorem checkParameters_parts {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (hc : RSMMain.checkParameters d = true) : RSMMain.checkReplicas d =
      true := by
  simp only [RSMMain.checkParameters, Bool.and_eq_true] at hc
  exact hc.2

theorem checkParameters_configured {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool)
    (hd : RSMMain.checkParameters d = true) :
    RSMImplementation.rsConfigured (Network.Params.ranked d.directory.dir
      (Network.Params.mask honest (RSMMain.makeRecord d))) := by
  simp only [RSMMain.checkParameters, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, -⟩, -⟩ := hd
  rw [rsmParams_ranked d honest]
  intro i p hp
  rw [(rankedRecords_honest hp).1]
  exact ⟨h1, h2, h3, h4, h5⟩

theorem rsm_makeParameters_idq {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) :
    let rparams := Network.Params.ranked d.directory.dir
      (Network.Params.mask honest (RSMMain.makeRecord d))
    ProofBuilder.Params.Identities ReplicationServiceAPI.Parameters.size
      ReplicationServiceAPI.Parameters.id rparams ∧
    ProofBuilder.Params.DirectoryAt ReplicationServiceAPI.Parameters.dir
      d.directory.dir rparams := by
  intro rparams
  have hr : rparams = rsmParams d honest := rsmParams_ranked d honest
  rw [hr]
  refine
      ⟨fun j p hp => ?_, fun j p hp => by rw [(rankedRecords_honest hp).1]; rfl⟩
  obtain ⟨rfl, -, -⟩ := rankedRecords_honest hp
  exact ⟨by simp [ReplicationServiceAPI.Parameters.size, rsmRecord], rfl⟩

theorem rsm_makeParameters_ok {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) : ProofBuilder.Params.PublicAt
      ReplicationServiceAPI.Parameters.toPublicParameters
      { init := d.init } (rsmParams d honest) ∧
    ProofBuilder.Params.PublicAt ReplicationServiceAPI.Parameters.priv
      { leader := d.priv.leader, cduration := d.priv.cduration, vduration :=
          d.priv.vduration,
        capacity := d.priv.capacity, allotment :=
          d.priv.allotment, period := d.priv.period,
        window := d.priv.window, ppspeculate := d.priv.ppspeculate, maxBatch :=
          d.priv.maxBatch,
        replicas := d.replicas } (rsmParams d honest) :=
  ⟨fun _ _ hp => by rw [(rankedRecords_honest hp).1]; rfl,
    fun _ _ hp => by rw [(rankedRecords_honest hp).1]; rfl⟩

theorem rsm_makeRecord_keyed {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig) :
      ProofBuilder.Params.KeyedPublicAt
      ReplicationServiceAPI.Parameters.toPublicParameters
      { init := d.init } (RSMMain.makeRecord d) := by
  intro k p hp
  obtain ⟨_, rfl⟩ := rsm_makeRecord_some d hp
  rfl

theorem rsm_makeParameters_implParamsOk {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) (hadm : RSMMain.Environment d honest)
    (hcheck : RSMMain.checkParameters d = true) :
    RSMZChild.EdgeParamsOk d.directory.dir (Network.Params.ranked
      d.directory.dir (Network.Params.mask honest (RSMMain.makeRecord d))) := by
  have hidq := rsm_makeParameters_idq d honest
  have hrep := checkParameters_parts d hcheck
  have hconf := checkParameters_configured d honest hcheck
  rw [rsmParams_ranked d honest] at hidq hconf ⊢
  exact ⟨⟨hconf, hidq.1, rsmParams_existsHonest d honest hadm,
      ⟨_, (rsm_makeParameters_ok d honest).2⟩⟩,
    ⟨_, (rsm_makeParameters_ok d honest).1⟩,
    rsmParams_replicaQuorum d honest hadm (checkReplicas_sub d hrep),
    hidq.2⟩

theorem rsm_topLevel_proof : RSMTopLevelTheorem := by
  intro Nonce _ A init0 h h'
  have hok := rsm_tree_ok (Nonce := Nonce) A init0 h h'
  let rt := rsmTree (Nonce := Nonce) A init0
  exact ⟨_, _,
    ProofBuilderImplementation.treeToTopLevel rt RSMMain.Environment
      RSMMain.checkParameters
      RSMMain.makeRecord (fun d => d.directory.dir)
      (fun d => { init := d.init }),
    rfl, rfl,
    ProofBuilderImplementation.establish_topLevelStatement rt
      RSMMain.Environment RSMMain.checkParameters RSMMain.makeRecord
        (fun d => d.directory.dir) (fun d => { init := d.init }) hok.2.2.1
      (fun _ pub _ h _ => ⟨pub, h⟩)
      (fun d honest hd hc => ⟨keyedPublicAt_mask _ _ honest _
          (rsm_makeRecord_keyed d),
        hok.2.1 _ _ (rsm_makeParameters_implParamsOk d honest hd hc)⟩) rfl,
    rfl, rfl,
      ((RSMMain.build_eq_treeBuild A init0).trans hok.2.2.2).symm⟩

def RSMDeploymentOk {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig) : Prop :=
  0 < d.priv.capacity ∧ 0 < d.priv.allotment ∧
    d.priv.allotment * d.directory.size < d.priv.capacity ∧
    0 < d.priv.period ∧ d.priv.period < d.priv.window ∧ 0 < d.priv.ppspeculate ∧
    d.priv.leader < d.directory.size ∧
    RSMMain.checkReplicas d = true

theorem checkParameters_iff {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig) :
    RSMMain.checkParameters d = true ↔ RSMDeploymentOk d := by
  simp only [RSMMain.checkParameters, RSMDeploymentOk, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]

theorem checkReplicas_self {Machine : Type}
    (d : RSMMain.Config Machine RSMMain.PrivConfig)
    (hr : d.replicas = d.directory) (hl : d.priv.leader = 0)
    (hn : 0 < d.directory.size) : RSMMain.checkReplicas d = true := by
  simp only [RSMMain.checkReplicas, Bool.and_eq_true, Array.all_eq_true,
    decide_eq_true_eq, hr, hl]
  exact ⟨fun i hi => d.directory.addr_ok _ (Array.getElem_mem_toList hi), hn⟩

theorem testConfig_ok {Machine : Type} (directory : Runtime.Directory.Indexed)
    (hn : 0 < directory.size) (init : Machine) :
    RSMMain.checkParameters (RSMMain.testConfig directory init) = true := by
  rw [checkParameters_iff]
  refine ⟨by
      simp only [RSMMain.testConfig, RSMMain.testCapacity,
        RSMMain.testAllotment]
      show 0 < 2 * 16 * directory.size
      omega,
    by simp [RSMMain.testConfig, RSMMain.testAllotment], by
      simp only [RSMMain.testConfig, RSMMain.testCapacity,
        RSMMain.testAllotment]
      show 16 * directory.size < 2 * 16 * directory.size
      omega,
    by simp [RSMMain.testConfig], by simp [RSMMain.testConfig],
    by simp [RSMMain.testConfig],
    by simpa [RSMMain.testConfig] using hn,
    checkReplicas_self _ rfl rfl hn⟩

theorem testConfig_environment {Machine : Type}
    (directory : Runtime.Directory.Indexed)
    (hn : 0 < directory.size) (init : Machine) :
    RSMMain.Environment (RSMMain.testConfig directory init)
    (fun _ => true) := by
  let d := RSMMain.testConfig directory init
  have hall : (RSMMain.replicaIds d).filter
      (fun i => (fun _ => true) (d.directory.key! i) = true) =
      RSMMain.replicaIds d :=
    Finset.filter_true_of_mem fun _ _ => rfl
  show Quorum.supermajority (RSMMain.replicaIds d).card
    ((RSMMain.replicaIds d).filter
      (fun i => (fun _ => true) (d.directory.key! i) = true)).card = true
  rw [hall]
  have hpos : 0 < (RSMMain.replicaIds d).card := by
    apply Finset.card_pos.2
    refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, ?_⟩⟩
    show (directory.idOfKey? (directory.key! 0)).isSome = true
    have hk : directory.key! 0 = (directory.entries[0]'hn).1 := by
      simp only [Runtime.Directory.Indexed.key!,
        getElem!_pos directory.entries 0 hn]
    rw [hk, directory.idOfKey?_getElem 0 hn]
    rfl
  simp only [Quorum.supermajority, decide_eq_true_eq]
  omega

def testDirectory : Runtime.Directory.Indexed :=
  .ofSorted
    #[(⟨ByteArray.mk #[0]⟩, "node0"), (⟨ByteArray.mk #[1]⟩, "node1"),
      (⟨ByteArray.mk #[2]⟩, "node2"), (⟨ByteArray.mk #[3]⟩, "node3")]
    (by decide) (by decide)

example {Machine : Type} (init : Machine) :
    RSMMain.checkParameters (RSMMain.testConfig testDirectory init) =
      true := testConfig_ok testDirectory (by decide) init

example {Machine : Type} (init : Machine) (honest : Runtime.PublicKey → Bool) :
    RSMImplementation.rsConfigured (Network.Params.ranked
        (RSMMain.testConfig testDirectory init).directory.dir
        (Network.Params.mask honest
          (RSMMain.makeRecord (RSMMain.testConfig testDirectory init)))) :=
  checkParameters_configured _ honest
    (testConfig_ok testDirectory (by decide) init)

example {Machine : Type} (init : Machine) :
    RSMMain.Environment (RSMMain.testConfig testDirectory init)
      (fun _ => true) :=
  testConfig_environment testDirectory (by decide) init

theorem payments_ranked (d : PaymentsMain.Config RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) :
    Network.Params.ranked d.service.directory.dir
        (Network.Params.mask honest (PaymentsMain.makeRecord d)) =
      (Network.Params.ranked d.service.directory.dir
        (Network.Params.mask honest (RSMMain.makeRecord d.service))).map
          (Option.map fun p =>
            ({ pay := p, user := d.user } :
              SimplePaymentsDirectImplementation.ImplParameters)) := by
  simp only [Network.Params.ranked, List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Network.Params.mask, PaymentsMain.makeRecord]
  split <;> rfl

theorem payParams_map
    (l : List (Option (RSMMain.Parameters PaymentsAPI.Balances)))
    (u : Runtime.PublicKey) :
    SimplePaymentsDirectRestriction.payParams (l.map (Option.map fun p =>
        ({ pay := p, user := u } :
          SimplePaymentsDirectImplementation.ImplParameters))) = l := by
  apply List.ext_getElem
  · simp [SimplePaymentsDirectRestriction.payParams]
  · intro i h1 h2
    simp only [SimplePaymentsDirectRestriction.payParams, Dafny.Seq.getElem_gen,
      List.getElem_map, Fin.getElem_fin]
    cases l[i] <;> rfl

theorem payParams_makeParameters (d : PaymentsMain.Config RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) :
    SimplePaymentsDirectRestriction.payParams
        (Network.Params.ranked d.service.directory.dir
          (Network.Params.mask honest (PaymentsMain.makeRecord d))) =
      Network.Params.ranked d.service.directory.dir
        (Network.Params.mask honest (RSMMain.makeRecord d.service)) := by
  rw [payments_ranked, payParams_map]

theorem payments_makeParameters_implParamsOk
    (d : PaymentsMain.Config RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool)
    (hadm : PaymentsMain.Environment d honest)
    (hc : PaymentsMain.checkParameters d = true) :
    SimplePaymentsDirectImplementation.implParamsOk
      (Network.Params.ranked d.service.directory.dir
        (Network.Params.mask honest (PaymentsMain.makeRecord d))) := by
  intro i p hp
  rw [payments_ranked] at hp
  obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hp
  obtain ⟨h1, h2⟩ := (rsm_makeParameters_idq d.service honest).1 i a ha
  exact ⟨by simp [h1], h2⟩

theorem payments_makeParameters_directoryAt
    (d : PaymentsMain.Config RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool)
    (hadm : PaymentsMain.Environment d honest)
    (hc : PaymentsMain.checkParameters d = true) :
    ProofBuilder.Params.DirectoryAt
      (fun q : SimplePaymentsDirectImplementation.ImplParameters => q.pay.dir)
      d.service.directory.dir (Network.Params.ranked d.service.directory.dir
          (Network.Params.mask honest (PaymentsMain.makeRecord d))) ∧
    ∀ i p, HonestNode (Network.Params.ranked d.service.directory.dir
        (Network.Params.mask honest (PaymentsMain.makeRecord d))) i p →
      p.pay.dir = d.service.directory := by
  have hD := (rsm_makeParameters_idq d.service honest).2
  refine ⟨fun i p hp => ?_, fun i p hp => ?_⟩
  · rw [payments_ranked] at hp
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hp
    exact hD i a ha
  · rw [payments_ranked] at hp
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hp
    exact Runtime.Directory.Indexed.ext_dir (hD i a ha)

theorem payments_makeParameters_userKnown
    (d : PaymentsMain.Config RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool)
    (hadm : PaymentsMain.Environment d honest)
    (hc : PaymentsMain.checkParameters d = true) :
    SimplePaymentsDirectRestriction.UserKnown (Network.Params.ranked
      d.service.directory.dir
        (Network.Params.mask honest (PaymentsMain.makeRecord d))) := by
  have hu : (d.service.directory.idOfKey? d.user).isSome = true := by
    simp only [PaymentsMain.checkParameters, Bool.and_eq_true] at hc
    exact hc.2
  intro i p hp
  rw [(payments_makeParameters_directoryAt d honest hadm hc).2 i p hp]
  rw [payments_ranked] at hp
  obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hp
  exact hu

theorem payments_childParams (d : PaymentsMain.Config RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) :
    JoinNetwork2.computeParams0
        (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp
            (Network.Params.ranked d.service.directory.dir
              (Network.Params.mask honest (PaymentsMain.makeRecord d)))) =
      Network.Params.ranked d.service.directory.dir
        (Network.Params.mask honest (RSMMain.makeRecord d.service)) := by
  rw [SimplePaymentsDirectRestriction.computeParams0_pp,
    payParams_makeParameters]

theorem payments_makeParameters_ok (d : PaymentsMain.Config RSMMain.PrivConfig)
    (honest : Runtime.PublicKey → Bool) :
    ProofBuilder.Params.KeyedPublicAt SimplePaymentsAPI.Parameters.user d.user
      (Network.Params.mask honest (PaymentsMain.makeRecord d)) ∧
    ProofBuilder.Params.KeyedPublicAt
      (fun p : SimplePaymentsDirectImplementation.ImplParameters => p.pay.init)
      d.service.init
        (Network.Params.mask honest (PaymentsMain.makeRecord d)) := by
  refine ⟨keyedPublicAt_mask _ _ _ _ ?_, keyedPublicAt_mask _ _ _ _ ?_⟩
  · intro k p hp
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hp
    rfl
  · intro k p hp
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact congrArg (·.init) (rsm_makeRecord_keyed d.service k a ha)

theorem buildKG_leaf_eq {Nonce : Type} (A : ReplicationServiceAPI.App)
    [i1 : DecidableEq A.Machine] [i2 : DecidableEq A.Result]
    (init0 : A.Machine) : (RSMMain.buildKG (Env := EnumeratedNetwork.Buffer)
      (LazySig := EnumeratedNetwork.LazySignature) A init0).leaf =
      (rsmTree (Nonce := Nonce) A init0).prog := by
  have h1 : i1 = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  have h2 : i2 = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  subst h1 h2
  rw [RSMMain.buildKG.leaf_rp]
  rfl

theorem rsm_payments_proof : RSMPaymentsTheorem := by
  intro Nonce _ init0 opcodec mcodec rcodec h h'
  let A := PaymentsAPI.app opcodec mcodec rcodec
  let rt := rsmTree (Nonce := Nonce) A init0
  have hrt := rsmTree_ok (Nonce := Nonce) A init0 (by convert h) (by convert h')

  have hst := SimplePaymentsTopLevel.simple_payments_from_service rt hrt.1 rfl
    rfl rfl
  let st := SimplePaymentsTopLevel.simplePaymentsTree rt
  exact ⟨_, _, rt.prog,
    ProofBuilderImplementation.treeToTopLevel st PaymentsMain.Environment
      PaymentsMain.checkParameters PaymentsMain.makeRecord
      (fun d : PaymentsMain.Config RSMMain.PrivConfig =>
          d.service.directory.dir)
      (fun d : PaymentsMain.Config RSMMain.PrivConfig =>
          (d.user, d.service.init)),
    rfl, rfl,
    ProofBuilderImplementation.establish_topLevelStatement st
      PaymentsMain.Environment
      PaymentsMain.checkParameters PaymentsMain.makeRecord
      (fun d : PaymentsMain.Config RSMMain.PrivConfig =>
          d.service.directory.dir)
      (fun d : PaymentsMain.Config RSMMain.PrivConfig =>
          (d.user, d.service.init)) hst.1
      (fun _ pub _ h _ => ⟨pub, h⟩)
      (fun d honest hd hc => ⟨
        fun i p hp => Prod.ext ((payments_makeParameters_ok d honest).1 i p hp)
          ((payments_makeParameters_ok d honest).2 i p hp),
        SimplePaymentsTopLevel.simplePaymentsTree_impl_of rt
          (payments_makeParameters_implParamsOk d honest hd hc)
          (payments_makeParameters_directoryAt d honest hd hc).1
          (payments_makeParameters_userKnown d honest hd hc)
          (by
            rw [payments_childParams d honest]
            exact hrt.2 _ _ (rsm_makeParameters_implParamsOk d.service honest hd
              (by simp only [PaymentsMain.checkParameters, Bool.and_eq_true]
                    at hc
                  exact hc.1)))⟩)
      rfl,
    rfl, rfl,
      (congrArg (fun l => ProgramBuilder.build (simplePaymentsProgram l))
        (buildKG_leaf_eq (Nonce := Nonce) A init0)).symm,
    rfl, by rw [RSMMain.build_eq_treeBuild]
            convert (rsm_tree_ok (Nonce := Nonce) A init0 (by convert h)
              (by convert h')).2.2.2⟩

theorem simplePayments_topLevel_proof : SimplePaymentsTopLevelTheorem := by
  intro Nonce _ init0 opcodec mcodec rcodec h h'
  let A := PaymentsAPI.app opcodec mcodec rcodec
  let rt := rsmTree (Nonce := Nonce) A init0
  have hrt := rsmTree_ok (Nonce := Nonce) A init0 (by convert h) (by convert h')

  have hst := SimplePaymentsTopLevel.simple_payments_from_service rt hrt.1 rfl
    rfl rfl
  let st := SimplePaymentsTopLevel.simplePaymentsTree rt
  exact ⟨_, _,
    ProofBuilderImplementation.treeToTopLevel st PaymentsMain.Environment
      PaymentsMain.checkParameters PaymentsMain.makeRecord
      (fun d : PaymentsMain.Config RSMMain.PrivConfig =>
          d.service.directory.dir)
      (fun d : PaymentsMain.Config RSMMain.PrivConfig =>
          (d.user, d.service.init)),
    rfl, rfl,
    ProofBuilderImplementation.establish_topLevelStatement st
      PaymentsMain.Environment
      PaymentsMain.checkParameters PaymentsMain.makeRecord
      (fun d : PaymentsMain.Config RSMMain.PrivConfig =>
          d.service.directory.dir)
      (fun d : PaymentsMain.Config RSMMain.PrivConfig =>
          (d.user, d.service.init)) hst.1
      (fun _ pub _ h _ => ⟨pub, h⟩)
      (fun d honest hd hc => ⟨
        fun i p hp => Prod.ext ((payments_makeParameters_ok d honest).1 i p hp)
          ((payments_makeParameters_ok d honest).2 i p hp),
        SimplePaymentsTopLevel.simplePaymentsTree_impl_of rt
          (payments_makeParameters_implParamsOk d honest hd hc)
          (payments_makeParameters_directoryAt d honest hd hc).1
          (payments_makeParameters_userKnown d honest hd hc)
          (by
            rw [payments_childParams d honest]
            exact hrt.2 _ _ (rsm_makeParameters_implParamsOk d.service honest hd
              (by simp only [PaymentsMain.checkParameters, Bool.and_eq_true]
                    at hc
                  exact hc.1)))⟩)
      rfl,
    rfl, rfl,
      (congrArg (fun l => ProgramBuilder.build (simplePaymentsProgram l))
        (buildKG_leaf_eq (Nonce := Nonce) A init0)).symm⟩

theorem payments_testConfig_ok (directory : Runtime.Directory.Indexed)
    (hn : 0 < directory.size) (init : PaymentsAPI.Balances) :
    PaymentsMain.checkParameters (PaymentsMain.testConfig directory init) =
      true := by
  have hk : directory.key! 0 = (directory.entries[0]'hn).1 := by
    simp only [Runtime.Directory.Indexed.key!,
        getElem!_pos directory.entries 0 hn]
  simp only [PaymentsMain.checkParameters, PaymentsMain.testConfig,
    testConfig_ok directory hn init, Bool.true_and, hk]
  show (directory.idOfKey? (directory.entries[0]'hn).1).isSome = true
  rw [directory.idOfKey?_getElem 0 hn]
  rfl

example (init : PaymentsAPI.Balances) : PaymentsMain.Environment
      (PaymentsMain.testConfig testDirectory init) (fun _ => true) :=
  testConfig_environment testDirectory (by decide) init

example (init : PaymentsAPI.Balances) : PaymentsMain.checkParameters
      (PaymentsMain.testConfig testDirectory init) = true :=
  payments_testConfig_ok testDirectory (by decide) init

end TopLevel
