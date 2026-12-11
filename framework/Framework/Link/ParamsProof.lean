import Framework.Link.Spec
import Framework.Link.Params
import Framework.HonestNodeProof

namespace ProofBuilder

namespace Params

theorem PublicAt.map {APP APP' Pub : Type} {f : APP → APP'}
    {toPublic : APP' → Pub} {params : List (Option APP)} {pub : Pub} :
    PublicAt toPublic pub (params.map (Option.map f)) ↔
      PublicAt (fun p => toPublic (f p)) pub params := by
  constructor
  · intro h i p hp
    exact h i (f p) (honestNode_map.2 ⟨p, hp, rfl⟩)
  · intro h i q hq
    obtain ⟨p, hp, rfl⟩ := honestNode_map.1 hq
    exact h i p hp

theorem Agree.map {APP APP' Pub : Type} {f : APP → APP'} {toPublic : APP' → Pub}
    {params : List (Option APP)} : Agree toPublic (params.map (Option.map f)) ↔
      Agree (fun p => toPublic (f p)) params :=
  exists_congr fun _ => PublicAt.map

theorem honestNode_iff_of_honestNodes_eq {A B : Type} {a : List (Option A)}
    {b : List (Option B)}
    (h : EnumeratedNetwork.honestNodes a = EnumeratedNetwork.honestNodes b) (i : Nat) :
    (∃ x, HonestNode a i x) ↔ ∃ y, HonestNode b i y := by
  have h' := congrArg (fun l => l[i]?) h
  simp only [EnumeratedNetwork.honestNodes, List.getElem?_map] at h'
  unfold HonestNode
  rcases ha : a[i]? with _ | _ | x <;> rcases hb : b[i]? with _ | _ | y <;>
    simp_all

theorem mapParams_map {A B : Type} (f : A → B) (params : List (Option A)) :
    mapParams f params = params.map (Option.map f) := by
  apply List.ext_getElem
  · simp [mapParams]
  · intro i h1 h2
    simp only [mapParams, Dafny.Seq.getElem_gen, List.getElem_map,
        Fin.getElem_fin]
    split <;> simp_all

theorem computeParams_map {K A B : Type} (pgen : K → A → B) (k : K)
    (params : List (Option A)) : JoinNetwork.computeParams params pgen k =
      params.map (Option.map (pgen k)) := by
  apply List.ext_getElem
  · simp [JoinNetwork.computeParams]
  · intro i h1 h2
    simp only [JoinNetwork.computeParams, Dafny.Seq.getElem_gen,
        List.getElem_map, Fin.getElem_fin]
    split <;> simp_all

theorem mapParams_identity {T : Type} (l : List (Option T)) :
    mapParams Function_.identity l = l := by
  rw [mapParams_map]
  have : Option.map (Function_.identity (T := T)) = id :=
      funext fun o => by cases o <;> rfl
  rw [this, List.map_id]

theorem honestNode_computeParams_identity {A B : Type}
    (pgen : Nat → A → B) (key : Nat)
    (params : List (Option A)) (i : Nat) (q : B) :
    HonestNode (JoinNetwork.computeParams (mapParams Function_.identity params)
      pgen key) i q ↔ ∃ a, HonestNode params i a ∧ pgen key a = q := by
  rw [mapParams_identity, computeParams_map, honestNode_map]

theorem computeParams0_map {A B : Type} (params : List (Option (A × B))) :
    JoinNetwork2.computeParams0 params = params.map (Option.map (·.1)) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams0]
  · intro i h1 h2
    simp only [JoinNetwork2.computeParams0, Dafny.Seq.getElem_gen,
      List.getElem_map, Fin.getElem_fin]
    split <;> simp_all

theorem computeParams1_map {A B : Type} (params : List (Option (A × B))) :
    JoinNetwork2.computeParams1 params = params.map (Option.map (·.2)) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams1]
  · intro i h1 h2
    simp only [JoinNetwork2.computeParams1, Dafny.Seq.getElem_gen,
      List.getElem_map, Fin.getElem_fin]
    split <;> simp_all

end Params

theorem honestNodes_mapParams {PP APP : Type} (pp : APP → PP)
    (params : List (Option APP)) :
    ProofBuilder.honestNodes (ProofBuilder.mapParams pp params) =
      ProofBuilder.honestNodes params := by
  apply List.ext_getElem
  · simp [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes, ProofBuilder.mapParams]
  · intro i h1 h2
    have hi : i < params.length := by
      simpa [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes] using h2
    simp only [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes,
      ProofBuilder.mapParams,
      Dafny.Seq.gen, List.getElem_map, List.getElem_ofFn, Fin.getElem_fin]
    cases params[i] <;> rfl

end ProofBuilder
