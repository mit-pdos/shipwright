import Framework.NoPanic

abbrev HonestNode {T : Type} (nodes : List (Option T)) (id : Nat) (node : T) :
    Prop :=
  nodes[id]? = some (some node)

def ifHonest {T α : Type} (nodes : List (Option T)) (id : Nat)
    (f : T → α) (e : α) : α :=
  match nodes[id]? with
  | some (some node) => f node
  | _ => e
