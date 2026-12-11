import Framework.HonestNode
import Framework.Runtime
import Framework.NodeRuntime

namespace ProofBuilder

namespace Params

def Identities {APP : Type} (size id : APP → Nat) (params : List (Option APP)) :
    Prop :=
  ∀ (i : Nat) (p : APP), HonestNode params i p →
    size p = params.length ∧ id p = i

def PublicAt {APP Pub : Type} (toPublic : APP → Pub) (pub : Pub)
    (params : List (Option APP)) : Prop :=
  ∀ (i : Nat) (p : APP), HonestNode params i p → toPublic p = pub

def KeyedPublicAt {APP Pub : Type} (toPublic : APP → Pub) (pub : Pub)
    (params : Runtime.PublicKey → Option APP) : Prop :=
  ∀ (k : Runtime.PublicKey) (p : APP), params k = some p → toPublic p = pub

def Agree {APP Pub : Type} (toPublic : APP → Pub) (params : List (Option APP)) :
    Prop :=
  ∃ pub, PublicAt toPublic pub params

def DirectoryAt {APP : Type} (dirOf : APP → Runtime.Directory.Indexed)
    (dir : Runtime.Directory) (params : List (Option APP)) : Prop :=
  ∀ (i : Nat) (p : APP), HonestNode params i p → (dirOf p).dir = dir

end Params

end ProofBuilder
