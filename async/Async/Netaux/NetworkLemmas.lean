import Async.Network

open Runtime (NodeID)

namespace Async.Network

open EnumeratedNetwork (Envelope)

def LazySignature.msg : LazySignature → Message
  | .sig msg => msg
  | .share msg => msg

theorem LazySignature.mem_sigMessages (sigs : List LazySignature)
    (m : Message) :
    m ∈ LazySignature.sigMessages sigs ↔ LazySignature.sig m ∈ sigs := by
  simp only [LazySignature.sigMessages, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, he⟩
    cases l with
    | sig m' => cases he; exact hl
    | share _ => cases he
  · intro h; exact ⟨_, h, rfl⟩

theorem LazySignature.mem_shareMessages (sigs : List LazySignature)
    (m : Message) :
    m ∈ LazySignature.shareMessages sigs ↔ LazySignature.share m ∈ sigs := by
  simp only [LazySignature.shareMessages, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, he⟩
    cases l with
    | sig _ => cases he
    | share m' => cases he; exact hl
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_ofFn_envelope (msgs : List Message) (src : Nat) (e : Envelope) :
    e ∈ Dafny.Set.ofFn msgs.length (fun i => Envelope.mk src msgs[i]!) ↔
      e.src = src ∧ e.msg ∈ msgs := by
  simp only [Dafny.Set.mem_ofFn, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨rfl, i, hi, (getElem!_pos msgs i hi).symm⟩
  · rintro ⟨hs, i, hi, hm⟩
    refine ⟨i, hi, ?_⟩
    cases e
    simp only at hs hm
    rw [getElem!_pos msgs i hi, hm, hs]

theorem mem_sealMessages (transmits : Finset Transmission) (src : Nat)
    (e : Envelope) :
    e ∈ sealMessages transmits src ↔
      e.src = src ∧ ∃ tx ∈ transmits, LazySignature.sig e.msg ∈ tx.sigs := by
  simp only [sealMessages, Finset.mem_biUnion, mem_ofFn_envelope,
    LazySignature.mem_sigMessages]
  constructor
  · rintro ⟨tx, htx, hs, hm⟩; exact ⟨hs, tx, htx, hm⟩
  · rintro ⟨hs, tx, htx, hm⟩; exact ⟨tx, htx, hs, hm⟩

theorem mem_sealShares (transmits : Finset Transmission) (src : Nat)
    (e : Envelope) :
    e ∈ sealShares transmits src ↔
      e.src = src ∧ ∃ tx ∈ transmits, LazySignature.share e.msg ∈ tx.sigs := by
  simp only [sealShares, Finset.mem_biUnion, mem_ofFn_envelope,
    LazySignature.mem_shareMessages]
  constructor
  · rintro ⟨tx, htx, hs, hm⟩; exact ⟨hs, tx, htx, hm⟩
  · rintro ⟨hs, tx, htx, hm⟩; exact ⟨tx, htx, hs, hm⟩

end Async.Network
