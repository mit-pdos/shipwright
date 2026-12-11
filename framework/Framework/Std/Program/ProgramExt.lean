import Framework.Runtime

namespace ProgramExt

theorem program_ext {PP N E C L Q : Type}
    {p q : Runtime.Program PP N E C L × Runtime.QueryHandler N L Q}
    (hi : p.1.init = q.1.init) (hh : ∀ n i, p.1.handle n i = q.1.handle n i)
    (hq : ∀ n i, p.2 n i = q.2 n i) : p = q := by
  obtain ⟨⟨pi, ph⟩, pq⟩ := p
  obtain ⟨⟨qi, qh⟩, qq⟩ := q
  have h1 : ph = qh := funext fun n => funext (hh n)
  have h2 : pq = qq := funext fun n => funext (hq n)
  simp only at hi
  subst hi h1 h2
  rfl

theorem program_transport {PP N E C L Q : Type}
    (P : Runtime.Program PP N E C L × Runtime.QueryHandler N L Q → Prop)
    {p q : Runtime.Program PP N E C L × Runtime.QueryHandler N L Q}
    (hi : p.1.init = q.1.init) (hh : ∀ n i, p.1.handle n i = q.1.handle n i)
    (hq : ∀ n i, p.2 n i = q.2 n i) (h : P q) : P p :=
  program_ext hi hh hq ▸ h

end ProgramExt
