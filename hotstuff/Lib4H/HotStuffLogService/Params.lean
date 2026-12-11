import Lib4H.HotStuffLogService.Defs
import Lib4H.HotStuff.ChainImplementation
import Lib4H.HotStuff.ChainStateImplementation
import Lib4H.HotStuff.RClientsImplementation
import Framework.HonestNodeProof

open Runtime (Directory)
open ProofBuilder.Params

namespace HotStuffLogServiceRestriction

theorem childParamsOk (dir : Directory)
    (params : List (Option ImplParameters)) (hI : ImplParamsOk dir params)
    (hpub : Agree ReplicatedLogServiceAPI.Parameters.toPublicParameters
      params) :
    ChildParamsOk (ProofBuilder.mapParams HotStuffLogServiceImplementation.pp
      params) := by
  obtain ⟨pr, hpr⟩ := hI.2
  obtain ⟨pb, hpb⟩ := hpub
  have hdir : ∀ i a, HonestNode params i a →
      a.dir.size = dir.ranked.length := by
    intro i a ha
    have hd : a.dir.dir = dir := hI.1.2 i a ha
    rw [Runtime.Directory.Indexed.size,
      ← Runtime.Directory.Indexed.length_ranked, hd]
  refine ⟨⟨⟨(⟨if pr.leader < dir.ranked.length then pr.leader else 0,
        pr.vduration⟩ : ChainAPI.PublicParameters), fun i q hq => ?_⟩,
      ⟨(⟨pr.cduration⟩ : ChainStateAPI.PublicParameters), fun i q hq => ?_⟩⟩,
    ⟨(⟨pb, if pr.leader < dir.ranked.length then pr.leader else 0⟩ :
      RClientsAPI.PublicParameters), fun i q hq => ?_⟩⟩ <;>
  simp only [computeParams0_map, computeParams1_map, mapParams_map,
    List.map_map, Option.map_comp_map] at hq <;>
  obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq <;>
  have h1 : a.priv = pr := hpr i a ha <;>
  have h2 : a.toPublicParameters = pb := hpb i a ha <;>
  have h3 : a.dir.size = dir.ranked.length := hdir i a ha <;>
  simp only [Function.comp_apply, HotStuffLogServiceImplementation.pp,
    HotStuffLogServiceImplementation.leaderClamp, h1, ← h2, h3]

end HotStuffLogServiceRestriction
