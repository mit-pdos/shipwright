import Framework.Temporal

open Classical

namespace TemporalCompatibility

theorem establish {Domain Codomain : Type} (fn : Domain → Codomain)
    (temp : BaseTemporal.T Codomain) (tr : Trace.T Domain) :
    BaseTemporal.Property (BaseTemporal.cofunctor fn temp) tr ↔
      BaseTemporal.Property temp (Trace.functor fn tr) := by
  induction temp generalizing tr with
  | t prop => rfl
  | t2 prop2 => rfl
  | always temp ih =>
    simp only [BaseTemporal.cofunctor, BaseTemporal.map, BaseTemporal.Property]
        at ih ⊢
    exact forall_congr' fun k => ih (Trace.shift tr k)
  | eventually temp ih =>
    simp only [BaseTemporal.cofunctor, BaseTemporal.map, BaseTemporal.Property]
        at ih ⊢
    exact exists_congr fun k => ih (Trace.shift tr k)

end TemporalCompatibility
