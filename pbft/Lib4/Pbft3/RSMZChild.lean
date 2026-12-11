import Lib4.Pbft3.RSMReplicas
import Lib4.Pbft3.ExecutorImplementation
import Lib4.Pbft3.ReplicatedLogServiceImplementation
import Framework.Linkaux.ProofBuilderZeroExtension

open Runtime (NodeID)
open ZeroExtensionRanks

namespace RSMZChild

variable {Machine : Type}

abbrev ZRecord (Machine : Type) :=
  ZeroExtensionProgram.Record (RSMImplementation.StackParameters Machine) Unit

def membersOf (q : List (Option (ZRecord Machine))) : Runtime.Directory :=
  (ProofBuilderZeroExtension.pubOf
    (fun _ : RSMImplementation.StackParameters Machine => ()) () q).2

def StackOk (dA : Runtime.Directory)
    (p : List (Option (RSMImplementation.StackParameters Machine))) : Prop :=
  ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.Params.Agree
        ReplicatedLogServiceAPI.Parameters.toPublicParameters)
      (ProofBuilder.Params.Agree
        (fun p : ExecutorAPI.Parameters Machine => p.toPublicParameters)) p ∧
    ProofBuilder.TreeFrom2ParamsOk
      (fun p => ProofBuilder.Params.UI dA p ∧
        ProofBuilder.Params.Agree ReplicatedLogServiceAPI.Parameters.priv p)
      ExecutorImplementation.implParamsOk p ∧
    ∀ i q, HonestNode p i q → q.1.issuers = q.2.dir.size ∧ i < q.1.issuers

def ZStackOk (dir : Runtime.Directory) (q : List (Option (ZRecord Machine))) :
    Prop :=
  let dA := membersOf q
  q.length = dir.size ∧ Sub dA dir ∧ AddrSub dA dir ∧
  (∀ j r, HonestNode q j r →
    ((∃ p, r.role = .inl p) ↔ (toMember dir dA j).isSome)) ∧
  StackOk dA (ZeroExtensionSpec.projParams dir dA q)

open ProofBuilder.Params

def ReplicaQuorum (dir : Runtime.Directory)
    (params : List (Option (RSMImplementation.ImplParameters Machine))) : Prop :=
  ∀ (i : Nat) (a : RSMImplementation.ImplParameters Machine),
    HonestNode params i a →
    Sub a.priv.replicas.dir dir ∧ AddrSub a.priv.replicas.dir dir ∧
    Quorum.supermajority a.priv.replicas.size
      (Partition.count (List.ofFn (n := a.priv.replicas.size) fun r =>
        params[toFull dir a.priv.replicas.dir r.1]!.isSome)) = true

def EdgeParamsOk (dir : Runtime.Directory)
    (params : List (Option (RSMImplementation.ImplParameters Machine))) : Prop :=
  RSMImplementation.rsImplParamsOk params ∧
    Agree ReplicationServiceAPI.Parameters.toPublicParameters params ∧
    ReplicaQuorum dir params ∧
    DirectoryAt ReplicationServiceAPI.Parameters.dir dir params

theorem sub_size_le {dA d : Runtime.Directory} (hs : Sub dA d) :
    dA.size ≤ d.size := by
  have := Finset.card_le_card_of_injOn (s := Finset.range dA.size)
    (t := Finset.range d.size) (fun i => toFull d dA i)
    (fun i hi => by
      simp only [Finset.coe_range, Set.mem_Iio] at hi ⊢
      exact toFull_lt hs hi)
    (fun i hi i' hi' he => toFull_inj hs (by simpa using hi) (by simpa using hi') he)
  simpa using this

section proj
variable {dir R : Runtime.Directory}
  {params : List (Option (RSMImplementation.ImplParameters Machine))}

abbrev zRecs (params : List (Option (RSMImplementation.ImplParameters Machine))) :
    List (Option (ZRecord Machine)) :=
  params.map (Option.map fun a => (RSMImplementation.pp a).2)

theorem proj_getElem? (hid : Identities ReplicationServiceAPI.Parameters.size
      ReplicationServiceAPI.Parameters.id params)
    (hD : DirectoryAt ReplicationServiceAPI.Parameters.dir dir params)
    (hR : ∀ i a, HonestNode params i a → a.priv.replicas.dir = R)
    (hs : Sub R dir) {r : Nat} (hr : r < R.size) :
    (ZeroExtensionSpec.projParams dir R (zRecs params))[r]? =
      some ((params[toFull dir R r]?.getD none).map
        fun a => RSMImplementation.stackAt a r) := by
  unfold ZeroExtensionSpec.projParams
  rw [List.getElem?_ofFn, dite_eq_left hr]
  simp only [Option.some.injEq, List.getElem?_map]
  cases h : params[toFull dir R r]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some a =>
      have ha : HonestNode params (toFull dir R r) a := h
      obtain ⟨h1, h2⟩ := hid _ a ha
      have hd := hD _ a ha
      have hra := hR _ a ha
      simp only [Option.map_some, Option.getD_some]
      rw [RSMReplicas.pp_member?, RSMReplicas.memberRank?_eq a (by
        rw [h2, h1]; exact ha.lt), h2, hd, hra, toMember_toFull hs hr]
      rfl

theorem honest_proj (hid : Identities ReplicationServiceAPI.Parameters.size
      ReplicationServiceAPI.Parameters.id params)
    (hD : DirectoryAt ReplicationServiceAPI.Parameters.dir dir params)
    (hR : ∀ i a, HonestNode params i a → a.priv.replicas.dir = R)
    (hs : Sub R dir) {r : Nat} {s : RSMImplementation.StackParameters Machine} :
    HonestNode (ZeroExtensionSpec.projParams dir R (zRecs params)) r s ↔
      r < R.size ∧ ∃ a, HonestNode params (toFull dir R r) a ∧
        s = RSMImplementation.stackAt a r := by
  constructor
  · intro h
    have hr : r < R.size := by
      have := h.lt
      simpa [ZeroExtensionSpec.projParams] using this
    unfold HonestNode at h
    rw [proj_getElem? hid hD hR hs hr] at h
    refine ⟨hr, ?_⟩
    cases e : params[toFull dir R r]? with
    | none => simp [e] at h
    | some o =>
      cases o with
      | none => simp [e] at h
      | some a =>
        simp only [e, Option.getD_some, Option.map_some, Option.some.injEq] at h
        exact ⟨a, e, h.symm⟩
  · rintro ⟨hr, a, ha, rfl⟩
    unfold HonestNode
    rw [proj_getElem? hid hD hR hs hr]
    have ha' : params[toFull dir R r]? = some (some a) := ha
    simp [ha']

theorem proj_isSome (hid : Identities ReplicationServiceAPI.Parameters.size
      ReplicationServiceAPI.Parameters.id params)
    (hD : DirectoryAt ReplicationServiceAPI.Parameters.dir dir params)
    (hR : ∀ i a, HonestNode params i a → a.priv.replicas.dir = R)
    (hs : Sub R dir) :
    (ZeroExtensionSpec.projParams dir R (zRecs params)).map Option.isSome =
      List.ofFn (n := R.size) fun r => params[toFull dir R r.1]!.isSome := by
  apply List.ext_getElem
  · simp [ZeroExtensionSpec.projParams]
  · intro r h1 h2
    have hr : r < R.size := by simpa using h2
    have h1' : r < (ZeroExtensionSpec.projParams dir R (zRecs params)).length := by
      simpa using h1
    rw [List.getElem_map, List.getElem_ofFn]
    have e := proj_getElem? hid hD hR hs hr
    have e' : (ZeroExtensionSpec.projParams dir R (zRecs params))[r] =
        (params[toFull dir R r]?.getD none).map
          fun a => RSMImplementation.stackAt a r := by
      have := (List.getElem?_eq_getElem h1').symm.trans e
      simpa using this
    rw [e', Option.isSome_map]
    by_cases hl : toFull dir R r < params.length
    · rw [List.getElem?_eq_getElem hl, getElem!_pos params _ hl]; rfl
    · rw [List.getElem?_eq_none (by omega), getElem!_neg params _ hl]; rfl

theorem stackAt_pub (a b : RSMImplementation.ImplParameters Machine)
    (hp : a.priv = b.priv) (hd : a.dir = b.dir) (hi : a.init = b.init)
    (r r' : Nat) :
    (RSMImplementation.stackAt a r).1.toPublicParameters =
        (RSMImplementation.stackAt b r').1.toPublicParameters ∧
      (RSMImplementation.stackAt a r).2.toPublicParameters =
        (RSMImplementation.stackAt b r').2.toPublicParameters ∧
      (RSMImplementation.stackAt a r).1.priv =
        (RSMImplementation.stackAt b r').1.priv := by
  simp only [RSMImplementation.stackAt, ReplicationServiceAPI.Parameters.size, hp, hd, hi,
    and_self]

theorem children_ok {dir : Runtime.Directory}
    {params : List (Option (RSMImplementation.ImplParameters Machine))}
    (h : EdgeParamsOk dir params) :
    FrontendImplementation.implParamsOkAt dir
        (params.map (Option.map fun a => (RSMImplementation.pp a).1)) ∧
      ZStackOk dir (zRecs params) := by
  obtain ⟨⟨-, hid, hex, hpriv⟩, hpub, hq, hD⟩ := h
  obtain ⟨i0, a0, ha0⟩ := hex
  let R := a0.priv.replicas.dir
  have hsame : ∀ i a, HonestNode params i a →
      a.priv = a0.priv ∧ a.dir = a0.dir ∧ a.init = a0.init := by
    intro i a ha
    obtain ⟨pv, hpv⟩ := hpriv
    obtain ⟨pu, hpu⟩ := hpub
    refine ⟨(hpv i a ha).trans (hpv i0 a0 ha0).symm,
      Runtime.Directory.Indexed.ext_dir ((hD i a ha).trans (hD i0 a0 ha0).symm), ?_⟩
    have := (hpu i a ha).trans (hpu i0 a0 ha0).symm
    exact congrArg (·.init) this
  have hR : ∀ i a, HonestNode params i a → a.priv.replicas.dir = R := fun i a ha => by
    rw [(hsame i a ha).1]
  obtain ⟨hs, has, hsup⟩ := hq i0 a0 ha0
  have hlen : params.length = dir.size := by
    rw [← (hid i0 a0 ha0).1, ReplicationServiceAPI.Parameters.size,
      Runtime.Directory.Indexed.size_eq, hD i0 a0 ha0]
  refine ⟨⟨fun j p hp => ?_, fun j p hp => ?_⟩, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hp
    simp only [List.length_map]
    exact hid j a ha
  · obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hp
    exact hD j a ha
  have hagree : Agree (ZeroExtensionSpec.toPublic
      (fun _ : RSMImplementation.StackParameters Machine => ())) (zRecs params) :=
    ⟨((), R), fun j r hr => by
      obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hr
      simp only [ZeroExtensionSpec.toPublic, RSMReplicas.pp_members, hR j a ha]⟩
  have hmem : membersOf (zRecs params) = R := by
    have := ProofBuilderZeroExtension.pubOf_of_agree
      (fun _ : RSMImplementation.StackParameters Machine => ()) () hagree
      (j := i0) (r := (RSMImplementation.pp a0).2) (honestNode_map.2 ⟨a0, ha0, rfl⟩)
    unfold membersOf
    rw [← this]
    rfl
  have hidR := hid
  refine ⟨by rw [List.length_map, hlen], hmem ▸ hs, hmem ▸ has, fun j r hr => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hr
    obtain ⟨h1, h2⟩ := hid j a ha
    rw [RSMReplicas.pp_role_inl_iff a (by rw [h2, h1]; exact ha.lt), h2, hD j a ha,
      hR j a ha, hmem]
  rw [hmem]
  have hpr := fun {r : Nat} {s : RSMImplementation.StackParameters Machine} =>
    honest_proj (r := r) (s := s) hidR hD hR hs
  have hplen : (ZeroExtensionSpec.projParams dir R (zRecs params)).length = R.size := by
    simp [ZeroExtensionSpec.projParams]
  have hRsz : a0.priv.replicas.size = R.size := Runtime.Directory.Indexed.size_eq _
  simp only [StackOk, ProofBuilder.TreeFrom2ParamsOk, computeParams0_map,
    computeParams1_map]
  rw [← and_assoc]
  refine ⟨?_, fun r p hp => ?_⟩
  swap
  ·
    obtain ⟨hr, a, ha, rfl⟩ := hpr.1 hp
    have hsz : a.size = dir.size := by
      rw [ReplicationServiceAPI.Parameters.size, Runtime.Directory.Indexed.size_eq,
        hD _ a ha]
    refine ⟨rfl, ?_⟩
    show r < a.size
    rw [hsz]
    exact lt_of_lt_of_le hr (sub_size_le hs)
  refine ⟨⟨⟨(RSMImplementation.stackAt a0 0).1.toPublicParameters, fun r p hp => ?_⟩,
    ⟨(RSMImplementation.stackAt a0 0).2.toPublicParameters, fun r p hp => ?_⟩⟩,
    ⟨⟨⟨fun r p hp => ?_, ?_⟩, fun r p hp => ?_⟩,
      ⟨(RSMImplementation.stackAt a0 0).1.priv, fun r p hp => ?_⟩⟩, fun r p hp => ?_⟩
  · obtain ⟨s, hs', rfl⟩ := honestNode_map.1 hp
    obtain ⟨-, a, ha, rfl⟩ := hpr.1 hs'
    obtain ⟨e1, e2, e3⟩ := hsame _ a ha
    exact (stackAt_pub a a0 e1 e2 e3 r 0).1
  · obtain ⟨s, hs', rfl⟩ := honestNode_map.1 hp
    obtain ⟨-, a, ha, rfl⟩ := hpr.1 hs'
    obtain ⟨e1, e2, e3⟩ := hsame _ a ha
    exact (stackAt_pub a a0 e1 e2 e3 r 0).2.1
  · obtain ⟨s, hs', rfl⟩ := honestNode_map.1 hp
    obtain ⟨hr, a, ha, rfl⟩ := hpr.1 hs'
    simp only [List.length_map, hplen]
    refine ⟨?_, rfl⟩
    show a.priv.replicas.size = R.size
    rw [(hsame _ a ha).1, hRsz]
  · unfold HonestQuorum
    have e : EnumeratedNetwork.honestNodes
        ((ZeroExtensionSpec.projParams dir R (zRecs params)).map
          (Option.map (·.1))) =
        List.ofFn (n := a0.priv.replicas.size) fun r =>
          params[toFull dir a0.priv.replicas.dir r.1]!.isSome := by
      unfold EnumeratedNetwork.honestNodes
      rw [List.map_map]
      have : (Option.isSome ∘ Option.map (fun x : RSMImplementation.StackParameters
          Machine => x.1)) = Option.isSome := by
        funext o; cases o <;> rfl
      rw [this, proj_isSome hidR hD hR hs]
      apply List.ext_getElem
      · simp [hRsz]
      · intro r h1 h2; simp [R]
    rw [e]
    simpa using hsup
  · obtain ⟨s, hs', rfl⟩ := honestNode_map.1 hp
    obtain ⟨-, a, ha, rfl⟩ := hpr.1 hs'
    show a.priv.replicas.dir = R
    exact hR _ a ha
  · obtain ⟨s, hs', rfl⟩ := honestNode_map.1 hp
    obtain ⟨-, a, ha, rfl⟩ := hpr.1 hs'
    obtain ⟨e1, e2, e3⟩ := hsame _ a ha
    exact (stackAt_pub a a0 e1 e2 e3 r 0).2.2
  · obtain ⟨s, hs', rfl⟩ := honestNode_map.1 hp
    obtain ⟨hr, a, ha, rfl⟩ := hpr.1 hs'
    simp only [List.length_map, hplen]
    refine ⟨?_, rfl⟩
    show a.priv.replicas.size = R.size
    rw [(hsame _ a ha).1, hRsz]

end proj

end RSMZChild
