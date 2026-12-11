import Framework.Runtime
import Framework.Dafny.Map

namespace Async.Runtime

export _root_.Runtime (PublicKey Address Message Signature Initializer Future
  Signer Verifier Transmitter Hasher)

inductive Event where
  | interrupt
  | message (msg : Message) (sigs : List Signature)
  deriving DecidableEq, Repr, Inhabited

abbrev Combiner :=
  Message → Dafny.Map PublicKey Signature → Option Signature

abbrev ThresholdVerifier :=
  Message → Signature → Future

structure Threshold (LazySignature : Type) where
  signShare : Signer LazySignature
  verifyShare : Verifier
  combine : Combiner
  verifyThreshold : ThresholdVerifier

structure Procedures (Environment LazySignature : Type) where
  sign : Signer LazySignature
  verify : Verifier
  hash : Hasher
  transmit : Transmitter Environment LazySignature
  threshold : Threshold LazySignature

structure Input (Environment Context LazySignature : Type) where
  sys : Procedures Environment LazySignature
  env : Environment
  ctx : Context
  evt : Event

abbrev Handler (Node Environment Context LazySignature : Type) :=
  Node → Input Environment Context LazySignature → Node × Environment

structure Program (Parameters Node Environment Context LazySignature : Type)
    where
  init : Initializer Parameters Node
  handle : Handler Node Environment Context LazySignature

structure QueryProcedures (LazySignature : Type) where
  sign : Signer LazySignature
  verify : Verifier
  hash : Hasher
  threshold : Threshold LazySignature

structure QueryInput (LazySignature : Type) where
  sys : QueryProcedures LazySignature
  evt : Event

abbrev QueryHandler (Node LazySignature Query : Type) :=
  Node → QueryInput LazySignature → Query

end Async.Runtime

namespace Dafny.Map

variable {K K' V : Type}

def rekeyList (f : K → Option K') (l : List (Σ _ : K, V)) :
    List (Σ _ : K', V) :=
  l.filterMap fun e => (f e.1).map fun k => ⟨k, e.2⟩

theorem keys_rekeyList (f : K → Option K') (l : List (Σ _ : K, V)) :
    (rekeyList f l).keys = l.keys.filterMap f := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [rekeyList] at ih ⊢
    rw [List.filterMap_cons, List.keys_cons, List.filterMap_cons]
    cases f e.1 <;> simp [ih]

theorem rekeyList_nodupKeys (f : K → Option K')
    (hf : ∀ a b k, f a = some k → f b = some k → a = b)
    {l : List (Σ _ : K, V)} (h : l.NodupKeys) : (rekeyList f l).NodupKeys := by
  unfold List.NodupKeys at h ⊢
  rw [keys_rekeyList]
  exact h.filterMap fun a b k ha hb => hf a b k ha hb

def rekey (m : Dafny.Map K V) (f : K → Option K')
    (hf : ∀ a b k, f a = some k → f b = some k → a = b) : Dafny.Map K' V :=
  ⟨Multiset.filterMap (fun e => (f e.1).map fun k => ⟨k, e.2⟩) m.entries, by
    obtain ⟨⟨l⟩, h⟩ := m
    exact rekeyList_nodupKeys f hf h⟩

end Dafny.Map
