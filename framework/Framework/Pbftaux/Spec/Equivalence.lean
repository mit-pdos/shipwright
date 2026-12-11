import Framework.NoPanic

namespace Equivalence_

def Relation {T : Type} (rel : T → T → Prop) : Prop :=
  (∀ x y, rel x y ↔ rel y x) ∧
  (∀ x y z, rel x y ∧ rel y z → rel x z)

end Equivalence_
