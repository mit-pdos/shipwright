import Framework.EnumeratedNetwork
import Framework.NodeRuntime

open Runtime (NodeID Time Message Future)

namespace EnumeratedNetwork

noncomputable def nodeVerify {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (signed : Finset Envelope) : NodeRuntime.Verifier :=
  fun src msg sig =>
    if src < honest.length then verify crypto honest signed src msg sig
    else { force := fun () => false }

def nodeTransmit (d : Runtime.Directory.Indexed) :
    NodeRuntime.Transmitter Buffer LazySignature :=
  fun buf dest msg sigs =>
    if dest < d.size then transmit buf (d.address! dest) msg sigs else buf

noncomputable def nodeProcedures {Nonce : Type} (crypto : Cryptosystem Nonce)
    (d : Runtime.Directory.Indexed) (honest : List Bool)
    (signed : Finset Envelope) (time : Time) :
    NodeRuntime.Procedures Buffer LazySignature :=
  { sign := EnumeratedNetwork.sign, verify := nodeVerify crypto honest signed,
    transmit := nodeTransmit d, clock := EnumeratedNetwork.clock time, hash := crypto.hash }

theorem verifier_verifyKey {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Addresses crypto.members} (honest : List Bool)
    (signed : Finset Envelope) (d : Runtime.Directory.Indexed)
    (hd : crypto.directory addr = d.dir) (hn : d.size = honest.length) :
    d.verifier (verifyKey crypto honest signed) =
      nodeVerify crypto honest signed := by
  have hd := Cryptosystem.members_eq_of_directory hd
  funext src msg sig
  simp only [Runtime.Directory.Indexed.verifier, nodeVerify]
  by_cases h : src < d.entries.size
  · have h' : src < honest.length := by rw [← hn]; exact h
    simp only [h, ↓reduceDIte, h', ↓reduceIte, verifyKey, hd,
      Runtime.Directory.Indexed.rank?_fst]
  · have h' : ¬ src < honest.length := by rw [← hn]; exact h
    simp only [h, ↓reduceDIte, h', ↓reduceIte]

theorem transmitter_transmit (d : Runtime.Directory.Indexed) :
    d.transmitter transmit = nodeTransmit d := by
  funext buf dest msg sigs
  simp only [Runtime.Directory.Indexed.transmitter, nodeTransmit,
    Runtime.Directory.Indexed.size, Runtime.Directory.Indexed.address!]
  by_cases h : dest < d.entries.size
  · simp only [h, ↓reduceDIte, ↓reduceIte, getElem!_pos d.entries dest h]
  · simp only [h, ↓reduceDIte, ↓reduceIte]

theorem procedures_atNodes {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Addresses crypto.members}
    (honest : List Bool) (signed : Finset Envelope) (time : Time)
    (d : Runtime.Directory.Indexed) (hd : crypto.directory addr = d.dir)
    (hn : d.size = honest.length) :
    (procedures crypto honest signed time).atNodes d =
      nodeProcedures crypto d honest signed time := by
  simp only [Runtime.Procedures.atNodes, procedures, nodeProcedures,
    verifier_verifyKey crypto honest signed d hd hn, transmitter_transmit]

theorem nodeVerify_of_lt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (signed : Finset Envelope) {src : NodeID}
    (h : src < honest.length) :
    nodeVerify crypto honest signed src = verify crypto honest signed src := by
  funext msg sig
  simp [nodeVerify, h]

theorem nodeVerify_eq_true_iff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (signed : Finset Envelope) (src : NodeID)
    (msg : Message) (sig : Signature) :
    nodeVerify crypto honest signed src msg sig () = true ↔
      src < honest.length ∧
        verify crypto honest signed src msg sig () = true := by
  by_cases h : src < honest.length <;> simp [nodeVerify, h]

theorem nodeTransmit_of_lt {d : Runtime.Directory.Indexed} {dest : NodeID}
    (h : dest < d.size) (buf : Buffer) (msg : Message)
    (sigs : List LazySignature) :
    nodeTransmit d buf dest msg sigs =
      transmit buf (d.address! dest) msg sigs := by
  simp [nodeTransmit, h]

theorem resolve_address! {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Addresses crypto.members)
    (d : Runtime.Directory.Indexed) (hd : crypto.directory addr = d.dir)
    {i : NodeID} (h : i < d.size) :
    ((crypto.directory addr).keyOfAddress? (d.address! i)).bind
      crypto.members.rank? = some i := by
  rw [Cryptosystem.members_eq_of_directory hd, hd,
    Runtime.Directory.Indexed.address!,
    getElem!_pos d.entries i h]
  exact d.rank?_keyOfAddress?_snd i h

theorem transmitMessages_address! {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Addresses crypto.members)
    (d : Runtime.Directory.Indexed) (hd : crypto.directory addr = d.dir)
    {i : NodeID} (h : i < d.size) (msg : Message) (sigs : List LazySignature)
    (src time : Nat) :
    transmitMessages crypto addr {⟨d.address! i, msg, sigs⟩} src time =
      {⟨time, i, src, msg, sigs⟩} := by
  simp only [transmitMessages, Finset.singleton_biUnion,
    resolve_address! crypto addr d hd h]

def rankAddress (dir : Runtime.Directory) (i : NodeID) : Runtime.Address :=
  ((dir.key? i).bind dir.address?).getD default

theorem address!_eq_rankAddress (d : Runtime.Directory.Indexed) {i : NodeID}
    (h : i < d.size) : d.address! i = rankAddress d.dir i := by
  have hk : d.dir.key? i = some (d.entries[i]'h).1 := by
    rw [← d.getElem_ranked i h]
    exact List.getElem?_eq_getElem _
  rw [Runtime.Directory.Indexed.address!, getElem!_pos d.entries i h,
    rankAddress, hk, Option.bind_some,
    d.addr_ok _ (Array.getElem_mem_toList h)]
  rfl

theorem resolve_rankAddress (dir : Runtime.Directory) {i : NodeID}
    (h : i < dir.size) :
    (dir.keyOfAddress? (rankAddress dir i)).bind dir.rank? = some i := by
  have hi : i < dir.ranked.length := by rw [Runtime.Members.length_ranked]; exact h
  have hk : dir.key? i = some dir.ranked[i] := List.getElem?_eq_getElem hi
  have hm : dir.ranked[i] ∈ dir.keys :=
    Runtime.Members.mem_ranked.mp (List.getElem_mem hi)
  have ha := Runtime.Directory.address?_of_mem hm
  rw [rankAddress, hk, Option.bind_some, ha, Option.getD_some,
    Runtime.Directory.keyOfAddress?_address? ha, Option.bind_some,
    Runtime.Members.rank?_key? hk]

theorem transmitter_union (d : Runtime.Directory.Indexed) (buf : Buffer)
    (i : NodeID) (msg : Message) (sigs : List LazySignature) :
    d.transmitter transmit buf i msg sigs =
      buf ∪ d.transmitter transmit ∅ i msg sigs := by
  simp only [Runtime.Directory.Indexed.transmitter]
  split
  · simp [transmit]
  · simp

theorem transmitter_mem (d : Runtime.Directory.Indexed) (i : NodeID)
    (msg : Message) (sigs : List LazySignature) (tx : Transmission)
    (h : tx ∈ d.transmitter transmit ∅ i msg sigs) :
    tx.msg = msg ∧ tx.sigs = sigs := by
  simp only [Runtime.Directory.Indexed.transmitter] at h
  split at h
  · simp only [transmit, Finset.empty_union, Finset.mem_singleton] at h
    subst h; exact ⟨rfl, rfl⟩
  · simp at h

theorem verifyKey_congr {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (s1 s2 : Finset Envelope) (pk : Runtime.PublicKey)
    (msg : Message) (sig : Signature)
    (h : ∀ src, verify crypto honest s1 src msg sig () =
      verify crypto honest s2 src msg sig ()) :
    verifyKey crypto honest s1 pk msg sig () =
      verifyKey crypto honest s2 pk msg sig () := by
  unfold verifyKey
  cases crypto.members.rank? pk with
  | some src => exact h src
  | none => rfl

theorem atNodes_verify_congr {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (s1 s2 : Finset Envelope)
    (d : Runtime.Directory.Indexed)
    (i : NodeID) (msg : Message) (sig : Signature)
    (h : ∀ src, verify crypto honest s1 src msg sig () =
      verify crypto honest s2 src msg sig ()) :
    d.verifier (verifyKey crypto honest s1) i msg sig () =
      d.verifier (verifyKey crypto honest s2) i msg sig () := by
  simp only [Runtime.Directory.Indexed.verifier]
  split
  · exact verifyKey_congr crypto honest s1 s2 _ msg sig h
  · rfl

end EnumeratedNetwork
