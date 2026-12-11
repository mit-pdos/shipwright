import ABC.AC.Leaf.Reduced

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.ACRemoveNetwork

def posList (st : Network.State Node) (p : NodeID → Node → Bool) :
    List NodeID :=
  (List.range st.nodes.length).filter fun j =>
    match st.nodes[j]? with
    | some (some nj) => p j nj
    | _ => false

theorem mem_posList (st : Network.State Node) (p : NodeID → Node → Bool)
    (j : NodeID) :
    j ∈ posList st p ↔ ∃ nj, HonestNode st.nodes j nj ∧ p j nj = true := by
  unfold posList
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨-, hm⟩
    split at hm
    · rename_i nj hx
      exact ⟨nj, hx, hm⟩
    · cases hm
  · rintro ⟨nj, hn, hp⟩
    refine ⟨hn.lt, ?_⟩
    unfold HonestNode at hn
    simp [hn, hp]

theorem posList_length_le (st : Network.State Node) (p : NodeID → Node → Bool) :
    (posList st p).length ≤ st.nodes.length := by
  unfold posList
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem posList_shrink {st st' : Network.State Node}
    {p p' : NodeID → Node → Bool} (hlen : st'.nodes.length = st.nodes.length)
    (h : ∀ j nj', HonestNode st'.nodes j nj' → p' j nj' = true →
      ∃ nj, HonestNode st.nodes j nj ∧ p j nj = true) :
    posList st' p' = posList st p ∨
      (posList st' p').length < (posList st p).length := by
  have key : ∀ j, j ∈ posList st' p' → j ∈ posList st p := by
    intro j hj
    rw [mem_posList] at hj ⊢
    obtain ⟨nj', hn', hp'⟩ := hj
    exact h j nj' hn' hp'
  unfold posList at key ⊢
  rw [hlen] at key ⊢
  apply ABCLemmas.filter_shrink
  intro j hj hq
  exact (List.mem_filter.1 (key j (List.mem_filter.2 ⟨hj, hq⟩))).2

def notSubmitted (st : Network.State Node) : List NodeID :=
  posList st fun _ nj => nj.submitted.isNone

def uncollected (st : Network.State Node) (ni : Node) (v : ByteArray) :
    List NodeID :=
  posList st fun j nj =>
    nj.submitted == some v && !ACImplementation.hasSubmit ni.submits j v

def litOther (v : ByteArray) (nj : Node) : Bool :=
  match nj.light with
  | some v' => v' != v
  | none => false

def lit (st : Network.State Node) (v : ByteArray) : List NodeID :=
  posList st fun _ nj => litOther v nj

def alarmNew (nk : Node) (nj : Node) : Bool :=
  match nj.alarmed with
  | some w => !(nk.fulls.any fun f => f.1 == w)
  | none => false

def alarmers (st : Network.State Node) (nk : Node) : List NodeID :=
  posList st fun _ nj => alarmNew nk nj

def lightEventAt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : Network.State Node) (j i : NodeID) :
    Network.MessageEvent :=
  match st.nodes[j]? with
  | some (some nj) =>
    match nj.light with
    | some v' => lightEvent crypto codec j v' i
    | none => wakeEvent codec i
  | _ => wakeEvent codec i

def fullEventAt (codec : Codec.Bytes Message) (st : Network.State Node)
    (j k : NodeID) : Network.MessageEvent :=
  match st.nodes[j]? with
  | some (some nj) =>
    match nj.alarmed with
    | some w => fullEvent codec j w (ACImplementation.certOf nj.submits w) k
    | none => wakeEvent codec k
  | _ => wakeEvent codec k

def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (params : List (Option ACAPI.Parameters))
    (task : AbstractAC.Task) (st : Network.State Node) :
    (Nat × Nat) × Network.Task :=
  match task with
  | .notifyF i => ((0, 0), .messageF (wakeEvent codec i))
  | .confirmF i =>
    match st.nodes[i]? with
    | some (some ni) =>
      match ni.submitted with
      | some v =>
        match uncollected st ni v with
        | j :: _ =>
          (((notSubmitted st).length, (uncollected st ni v).length),
            .messageF (submitEvent codec j v i))
        | [] => (((notSubmitted st).length, 0), .messageF (wakeEvent codec i))
      | none => ((0, 0), .messageF (wakeEvent codec i))
    | _ => ((0, 0), .messageF (wakeEvent codec i))
  | .alarmF i =>
    match st.nodes[i]? with
    | some (some ni) =>
      match ni.confirmed with
      | some v =>
        match lit st v with
        | j :: _ =>
          ((st.nodes.length - (lit st v).length, 0),
            .messageF (lightEventAt crypto codec st j i))
        | [] => ((0, 0), .messageF (wakeEvent codec i))
      | none => ((0, 0), .messageF (wakeEvent codec i))
    | _ => ((0, 0), .messageF (wakeEvent codec i))
  | .detectF k =>
    match st.nodes[k]? with
    | some (some nk) =>
      match alarmers st nk with
      | j :: _ =>
        ((2 - nk.fulls.length, st.nodes.length - (alarmers st nk).length),
          .messageF (fullEventAt codec st j k))
      | [] => ((0, 0), .messageF (wakeEvent codec k))
    | _ => ((0, 0), .messageF (wakeEvent codec k))

end Async.ACRemoveNetwork
