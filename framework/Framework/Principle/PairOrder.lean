import Framework.Measure

open Classical

namespace PairOrder

def F {Prefix Carrier : Type} (less : Order.T Prefix)
    (lessm : Order.T Carrier) : Order.T (Prefix × Carrier) :=
  let res := fun (mu : Prefix × Carrier) (mu' : Prefix × Carrier) =>
    less mu.1 mu'.1 ∨
    (mu.1 = mu'.1 ∧ lessm mu.2 mu'.2)
  res

end PairOrder
