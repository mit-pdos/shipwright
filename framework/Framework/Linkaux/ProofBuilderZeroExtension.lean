import Framework.Link.Implementation
import Framework.Linkaux.ZeroExtensionNetwork

open Runtime (NodeID Event PublicKey Time)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer Envelope)
open ZeroExtensionRanks ZeroExtensionSpec ZeroExtensionNetwork
open Classical

namespace ProofBuilderZeroExtension

section
variable {PP Pub : Type}

def firstPub (toPublicA : PP → Pub)
    (params : List (Option (ZeroExtensionProgram.Record PP Pub))) :
    Option (Pub × Runtime.Directory) :=
  params.findSome? fun o => o.map (ZeroExtensionSpec.toPublic toPublicA)

def pubOf (toPublicA : PP → Pub) (pub0 : Pub)
    (params : List (Option (ZeroExtensionProgram.Record PP Pub))) :
    Pub × Runtime.Directory :=
  (firstPub toPublicA params).getD (pub0, Runtime.Directory.empty)

end

def liftState {E Pub N CN : Type} (d : Runtime.Members)
    (pub : Pub × Runtime.Directory)
      (cN : List (Option (ZeroExtensionProgram.Node CN)))
    (a : ProofBuilder.AbstractState E N) :
    ProofBuilder.AbstractState (Extra E Pub) (Seat N) :=
  { stable := a.stable, delay := a.delay, time := a.time,
    extra := ⟨a.extra, pub, d⟩, nodes := liftNodes d pub.2 a.nodes cN }

section
variable {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M}

def treePub (t : ProofBuilder.Tree N NN O S)
    (params : List (Option (ZeroExtensionProgram.Record PP S.Pub))) :
    S.Pub × Runtime.Directory :=
  pubOf S.toPublic (S.toPublic t.prog.pp0) params

def ImplParamsOk (t : ProofBuilder.Tree N NN O S) (dir : Runtime.Directory)
    (params : List (Option (ZeroExtensionProgram.Record PP S.Pub))) : Prop :=
  let dA := (treePub t params).2
  params.length = dir.size ∧ Sub dA dir ∧ AddrSub dA dir ∧
  (∀ j r, HonestNode params j r →
    ((∃ p, r.role = .inl p) ↔ (toMember dir dA j).isSome)) ∧
  t.Admits dA (projParams dir dA params)

noncomputable def zeroExtensionRefinement (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) (_addr : EnumeratedNetwork.Addresses crypto.members)
    (params : List (Option (ZeroExtensionProgram.Record PP S.Pub))) :
    NetworkAbstraction.AbstractRefinement
      (ZeroExtensionProgram.Node N) M S.Context NN
      (sig S).State S.ExtraTransition (ProofBuilder.AbstractTask S.Task) O :=
  fun codec =>
    let d := crypto.members
    let pub := treePub t params
    let dA := pub.2
    let cA := memberCrypto crypto dA
    let rA := t.ref cA (memberCryptoAddr crypto dA) (projParams d dA params) codec
    { Less := rA.Less,
      st := fun cst => liftState d pub cst.nodes (rA.st (projState d dA cst)),
      tr := fun cst ctr => rA.tr (projState d dA cst) (projTr d dA cst ctr),
      measure := fun atask cst =>
        let r := rA.measure atask (projState d dA cst)
        (r.1, liftTask d dA r.2),
      Invar := fun cst =>
        rA.Invar (projState d dA cst) ∧
        ProofBuilder.CrossInvar cA t.spec.vx.Tickp
          (t.spec.vx.Qyp cA codec (t.priv cA)) t.prog.iface codec
          (projState d dA cst) (rA.st (projState d dA cst)) ∧
        NodesOk d dA cst.nodes }

noncomputable def zeroExtend (t : ProofBuilder.Tree N NN O S) :
    ProofBuilder.Tree (ZeroExtensionProgram.Node N) NN O (sig S) :=
  { prog := ZeroExtensionProgram.leaf t.prog,
    spec := { ParamsOk := ProofBuilder.Params.Agree
               (ZeroExtensionSpec.toPublic S.toPublic),
              vx := ZeroExtensionSpec.vertex t.spec.vx },
    priv := fun crypto =>
      (crypto.members, fun dA => t.priv (memberCrypto crypto dA)),
    ref := zeroExtensionRefinement t,
    ImplParamsOk := ImplParamsOk t,
    ContextStep := ZeroExtensionSpec.contextStep t.ContextStep }

def Admissible (t : ProofBuilder.Tree N NN O S) : Prop :=
  ∀ K : Finset PublicKey, ∃ (D : Runtime.Directory) (params : List (Option PP)),
    K ⊆ D.keys ∧ t.Admits D params

end

theorem wSigned_signedFilter {M : Type} (codec : Codec.Bytes M)
    (d D : Runtime.Members) (F : Finset PublicKey) (s : Finset Envelope) :
    wSigned d D F (NetworkAbstraction.signedFilter codec s) =
      NetworkAbstraction.signedFilter codec (wSigned d D F s) := by
  simp only [NetworkAbstraction.signedFilter_eq, wSigned]
  ext e
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e', ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨⟨e', ⟨h1, h3⟩, rfl⟩, h2⟩
  · rintro ⟨⟨e', ⟨h1, h3⟩, rfl⟩, h2⟩
    exact ⟨e', ⟨⟨h1, h2⟩, h3⟩, rfl⟩

section
variable {d : Runtime.Members} {dA : Runtime.Directory}

theorem honest_some_iff {T T' : Type} {l : List (Option T)}
    {l' : List (Option T')}
    (h : EnumeratedNetwork.honestNodes l = EnumeratedNetwork.honestNodes l')
    (i : Nat) : (∃ x : T, l[i]? = some (some x)) ↔
      (∃ x : T', l'[i]? = some (some x)) := by
  rw [← honest_iff, ← honest_iff, h]

theorem honestNodes_eq_of {T T' : Type} {l : List (Option T)}
    {l' : List (Option T')} (hl : l.length = l'.length)
    (h : ∀ i : Nat, (∃ x : T, l[i]? = some (some x)) ↔
        (∃ x : T', l'[i]? = some (some x))) :
    EnumeratedNetwork.honestNodes l = EnumeratedNetwork.honestNodes l' := by
  apply List.ext_getElem
  · simp [EnumeratedNetwork.honestNodes, hl]
  · intro i h1 h2
    have hi : i < l.length := by simpa [EnumeratedNetwork.honestNodes] using h1
    have hi' : i < l'.length := hl ▸ hi
    have := h i
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at this
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
    rcases hx : l[i] with _ | x <;> rcases hy : l'[i] with _ | y <;>
      simp_all

theorem liftNodes_congr {N CN : Type} (aN : List (Option N))
    {cN cN' : List (Option (ZeroExtensionProgram.Node CN))}
    (hc : ∀ j, toMember d dA j = none →
      ((∃ x : ZeroExtensionProgram.Node CN, cN[j]? = some (some x)) ↔
          (∃ x : ZeroExtensionProgram.Node CN, cN'[j]? = some (some x)))) :
    liftNodes d dA aN cN = liftNodes d dA aN cN' := by
  apply List.ext_getElem?
  intro j
  rw [liftNodes_getElem?, liftNodes_getElem?]
  split_ifs with hj
  · congr 1
    rcases hv : toMember d dA j with _ | i
    · have := hc j hv
      rcases h1 : cN[j]? with _ | _ | x <;>
        rcases h2 : cN'[j]? with _ | _ | y <;>
        simp_all
    · rfl
  · rfl

theorem projAbs_liftState (hs : Sub dA d) {PP PC M : Type}
    {S : ProofBuilder.Sig PP PC M} {CN : Type}
    (pub : S.Pub × Runtime.Directory) (hp : pub.2 = dA)
    (cN : List (Option (ZeroExtensionProgram.Node CN))) (a : S.State)
    (ha : a.nodes.length = dA.size) :
    projAbs (S := S) (liftState d pub cN a) = a := by
  subst hp
  obtain ⟨st, de, ti, ex, no⟩ := a
  simp only [projAbs, liftState]
  rw [projSeats_liftNodes hs _ _ ha]

theorem abstractState_ext {E N : Type} {x y : ProofBuilder.AbstractState E N}
    (h1 : x.stable = y.stable) (h2 : x.delay = y.delay) (h3 : x.time = y.time)
    (h4 : x.extra = y.extra) (h5 : x.nodes = y.nodes) : x = y := by
  cases x; cases y; simp_all

theorem next_stabilize {ES ET Node Ctx Nonce : Type}
    (tickOk : ProofBuilder.AbstractState ES Node → Prop)
    (nE : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → ES)
    (nN : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (s : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (h : tr.base = .global .stabilize) : ProofBuilder.next tickOk nE nN s tr =
      { s with extra := nE s tr, stable := true } := by
  unfold ProofBuilder.next
  rw [h]
  simp

theorem next_tick {ES ET Node Ctx Nonce : Type}
    (tickOk : ProofBuilder.AbstractState ES Node → Prop)
    (nE : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → ES)
    (nN : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (s : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (h : tr.base = .global .tick) : ProofBuilder.next tickOk nE nN s tr =
      if tickOk s then { s with extra := nE s tr, time := s.time + 1 }
      else s := by
  unfold ProofBuilder.next
  rw [h]
  by_cases ht : tickOk s <;> simp [ht]

theorem nextNodes_lift (hs : Sub dA d) {PP PC M NN : Type}
    {S : ProofBuilder.Sig PP PC M} (vx : ProofBuilder.Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (pcA : Runtime.Directory → PC) (pub : S.Pub × Runtime.Directory)
    (hp : pub.2 = dA) {CN : Type}
      (cN : List (Option (ZeroExtensionProgram.Node CN)))
    (a : S.State) (ha : a.nodes.length = dA.size) (atr : (sig S).Transition NN)
    (hnn : isNoop (projAtr (liftState d pub cN a) atr).base = false) :
    liftNodes d dA (ProofBuilder.nextNodes
        (vx.node' (memberCryptoAt d crypto dA) codec (pcA dA)) a
        (projAtr (liftState d pub cN a) atr)) cN =
      ProofBuilder.nextNodes
        ((ZeroExtensionSpec.vertex vx).node' crypto codec (d, pcA))
        (liftState d pub cN a) atr := by
  subst hp
  have hpa := projAbs_liftState hs pub rfl cN a ha
  apply List.ext_getElem?
  intro j
  rw [liftNodes_getElem?, AbstractProtocolImplementation.nextNodes_getElem?]
  simp only [liftState] at hnn ⊢
  rw [liftNodes_getElem?]
  split_ifs with hj
  · simp only [Option.map_some]
    congr 1
    rcases hv : toMember d pub.2 j with _ | i
    · simp only []
      rcases cN[j]? with _ | _ | x <;> rfl
    · simp only []
      rw [AbstractProtocolImplementation.nextNodes_getElem?]
      rcases a.nodes[i]? with _ | _ | n
      · rfl
      · rfl
      · simp only [Option.map_some, Option.bind_some, ZeroExtensionSpec.vertex,
          ZeroExtensionSpec.node']
        rw [ite_eq_right (by simp [hnn]), hv]
        simp only [memberCryptoOf, liftState] at hpa ⊢
        rw [hpa]
  · rfl

end

theorem next_lift {PP PC M NN : Type} {S : ProofBuilder.Sig PP PC M}
    (vx : ProofBuilder.Vertex S NN) (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (pcA : Runtime.Directory → PC)
    {d : Runtime.Members} {pub : S.Pub × Runtime.Directory}
    (hs : Sub pub.2 d) {CN : Type}
    (cN cN' : List (Option (ZeroExtensionProgram.Node CN)))
    (hc : ∀ j, toMember d pub.2 j = none →
      ((∃ x : ZeroExtensionProgram.Node CN, cN[j]? = some (some x)) ↔
        (∃ x : ZeroExtensionProgram.Node CN, cN'[j]? = some (some x))))
    (a : S.State) (ha : a.nodes.length = pub.2.size)
    (atr : (sig S).Transition NN) :
    liftState d pub cN' (ProofBuilder.next vx.Tickp
        (vx.extra' (memberCryptoAt d crypto pub.2) codec (pcA pub.2))
        (vx.node' (memberCryptoAt d crypto pub.2) codec (pcA pub.2)) a
        (projAtr (liftState d pub cN a) atr)) =
      ProofBuilder.next (ZeroExtensionSpec.vertex vx).Tickp
        ((ZeroExtensionSpec.vertex vx).extra' crypto codec (d, pcA))
        ((ZeroExtensionSpec.vertex vx).node' crypto codec (d, pcA))
        (liftState d pub cN a) atr := by
  have hpa : projAbs (S := S) (liftState d pub cN a) = a :=
    projAbs_liftState hs pub rfl cN a ha
  have hl : liftNodes d pub.2 a.nodes cN' = liftNodes d pub.2 a.nodes cN :=
    (liftNodes_congr a.nodes hc).symm
  have hx : (ZeroExtensionSpec.vertex vx).extra' crypto codec (d, pcA)
      (liftState d pub cN a) atr =
      if isNoop (projAtr (liftState d pub cN a) atr).base then
        ⟨a.extra, pub, d⟩
      else ⟨vx.extra' (memberCryptoAt d crypto pub.2) codec (pcA pub.2) a
        (projAtr (liftState d pub cN a) atr), pub, d⟩ := by
    simp only [ZeroExtensionSpec.vertex, ZeroExtensionSpec.extra',
      memberCryptoOf, hpa]
    rfl
  have htk : (ZeroExtensionSpec.vertex vx).Tickp (liftState d pub cN a) ↔
      vx.Tickp a := by simp only [ZeroExtensionSpec.vertex, hpa]
  generalize hA : projAtr (liftState d pub cN a) atr = atrA at hx
  have hbA : atrA.base = projBase d pub.2 atr.base := by rw [← hA]; rfl
  have hid : ∀ (s : ProofBuilder.AbstractState
      (Extra S.ExtraState S.Pub) (Seat S.Node))
      (f : ProofBuilder.AbstractState (Extra S.ExtraState S.Pub) (Seat S.Node) →
        (sig S).Transition NN → NodeID → Seat S.Node → Seat S.Node),
      (∀ id x, f s atr id x = x) →
        ProofBuilder.nextNodes f s atr = s.nodes := by
    intro s f hf
    apply List.ext_getElem?
    intro i
    rw [AbstractProtocolImplementation.nextNodes_getElem?]
    rcases s.nodes[i]? with _ | _ | x <;> simp [hf]
  rcases hb : atr.base with g | ⟨dest, c, l⟩
  · rw [hb] at hbA
    simp only [ZeroExtensionSpec.projBase] at hbA
    rcases g with _ | _ | _
    · rw [next_stabilize _ _ _ _ _ hbA, next_stabilize _ _ _ _ _ hb, hx]
      simp only [hbA, isNoop]
      apply abstractState_ext <;> simp [liftState, hl]
    · rw [next_tick _ _ _ _ _ hbA, next_tick _ _ _ _ _ hb]
      by_cases ht : vx.Tickp a
      · rw [ite_eq_left ht, ite_eq_left (htk.2 ht), hx]
        simp only [hbA, isNoop]
        apply abstractState_ext <;> simp [liftState, hl]
      · rw [ite_eq_right ht, ite_eq_right (fun h => ht (htk.1 h))]
        simp [liftState, hl]
    · rw [ProofBuilderImplementation.abstract_next_noop _ _ _ _ _ hbA,
        ProofBuilderImplementation.abstract_next_noop _ _ _ _ _ hb]
      simp [liftState, hl]
  · rw [hb] at hbA
    rw [ProofBuilderImplementation.abstract_next_local _ _ _ _ _ dest c l hb,
        hx]
    rcases hv : toMember d pub.2 dest with _ | i
    · simp only [ZeroExtensionSpec.projBase, hv] at hbA
      rw [ProofBuilderImplementation.abstract_next_noop _ _ _ _ _ hbA]
      simp only [hbA, isNoop, ite_true]
      have hn := hid (liftState d pub cN a)
        ((ZeroExtensionSpec.vertex vx).node' crypto codec (d, pcA)) (by
            intro id x
            rcases x with n | _
            · simp only [ZeroExtensionSpec.vertex, ZeroExtensionSpec.node']
              rw [ite_eq_left]
              rw [hA, hbA]
              rfl
            · rfl)
      apply abstractState_ext <;> try rfl
      simp only [liftState] at hn ⊢
      rw [hn, hl]
    · simp only [ZeroExtensionSpec.projBase, hv] at hbA
      rw [ProofBuilderImplementation.abstract_next_local _ _ _ _ _ _ _ _ hbA]
      simp only [hbA, isNoop]
      apply abstractState_ext <;> try rfl
      simp only [liftState]
      rw [show ∀ x, liftNodes d pub.2 x cN' = liftNodes d pub.2 x cN from
        fun x => (liftNodes_congr x hc).symm]
      have := nextNodes_lift hs vx crypto codec pcA pub rfl cN a ha atr
        (by rw [hA, hbA]; rfl)
      rw [hA] at this
      exact this

theorem filterCrypto_proj {NN N : Type} (crypto : Cryptosystem NN)
    {dA : Runtime.Directory} (hs : Sub dA crypto.members)
    {nodes : List (Option (ZeroExtensionProgram.Node N))}
    (hn : NodesOk crypto.members dA nodes) (s : Finset Envelope)
    (m : Dafny.Map Nat Time) {i : Nat} (hi : i < dA.size) :
    let sys := EnumeratedNetwork.procedures crypto
      (EnumeratedNetwork.honestNodes nodes) s
      (if toFull crypto.members dA i ∈ m then
        m.get! (toFull crypto.members dA i) else 0)
    let sysA := EnumeratedNetwork.procedures (memberCrypto crypto dA)
      (EnumeratedNetwork.honestNodes (projNodes crypto.members dA nodes))
      (projSigned crypto.members dA s)
      (if i ∈ projDonet crypto.members dA m then
        (projDonet crypto.members dA m).get! i else 0)
    ZeroExtensionProgram.filterCrypto dA.keys
        ({ sign := sys.sign, verify := sys.verify, hash := sys.hash } :
          ProgramQuery.Cryptography LazySignature) =
      { sign := sysA.sign, verify := sysA.verify, hash := sysA.hash } := by
  intro sys sysA
  simp only [ZeroExtensionProgram.filterCrypto, sys, sysA,
    EnumeratedNetwork.procedures,
    verify_proj crypto rfl hs hn s, memberCrypto_hash]

theorem crossInvar_lift {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M}
    (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) {pub : S.Pub × Runtime.Directory}
    (hs : Sub pub.2 crypto.members)
    (cst : EnumeratedNetwork.State (ZeroExtensionProgram.Node N))
    (hn : NodesOk crypto.members pub.2 cst.nodes) (a : S.State)
    (hx : ProofBuilder.CrossInvar (memberCrypto crypto pub.2) t.spec.vx.Tickp
        (t.spec.vx.Qyp (memberCrypto crypto pub.2) codec
          (t.priv (memberCrypto crypto pub.2)))
        t.prog.iface codec (projState crypto.members pub.2 cst) a)
    (hq : ProofBuilder.QueryValidCompatible t.spec.vx.Eqvqy
        (t.spec.vx.Qyp (memberCrypto crypto pub.2) codec
          (t.priv (memberCrypto crypto pub.2)))) :
    ProofBuilder.CrossInvar crypto (zeroExtend t).spec.vx.Tickp
      ((zeroExtend t).spec.vx.Qyp crypto codec ((zeroExtend t).priv crypto))
      (zeroExtend t).prog.iface codec cst
      (liftState crypto.members pub cst.nodes a) := by
  obtain ⟨hlen, hhon, hst, hde, hti, htk, hif⟩ := hx
  have ha : a.nodes.length = pub.2.size := by rw [← hlen]; simp [projState]
  have hpa : projAbs (S := S) (liftState crypto.members pub cst.nodes a) =
      a := projAbs_liftState hs pub rfl cst.nodes a ha
  refine ⟨?_, ?_, hst, hde, hti, ?_, ?_⟩
  · simp [liftState, hn.1]
  · apply honestNodes_eq_of (by simp [liftState, hn.1])
    intro j
    simp only [liftState]
    rw [liftNodes_getElem?]
    split_ifs with hj
    · rcases hv : toMember crypto.members pub.2 j with _ | i
      · simp only []
        rcases cst.nodes[j]? with _ | _ | x <;> simp
      · simp only []
        obtain ⟨hi, -, hf⟩ := toMember_some hv
        have h1 := projNodes_some_iff hs hn hi
        have h2 := honest_some_iff hhon i
        simp only [projState] at h2
        rw [hf] at h1
        rw [← h1, h2]
        rcases a.nodes[i]? with _ | _ | n <;> simp
    · have : cst.nodes[j]? = none := List.getElem?_eq_none (by rw [hn.1]; omega)
      simp [this]
  · intro htick
    simp only [zeroExtend, ZeroExtensionSpec.vertex, hpa]
    apply htk
    simp only [projState, projNodes_length]
    exact tickOk_proj hs _ (hn.1 ▸ htick)
  · intro id evt ⟨hid, hsome⟩
    obtain ⟨x, hx⟩ : ∃ x, cst.nodes[id]? = some (some x) := by
      have := honestNode_iff_get.2 ⟨⟨hid, hsome⟩, rfl⟩
      exact ⟨_, this⟩
    rw [HonestNode.get hx ⟨hid, hsome⟩]
    have hx' := hn.2 _ _ hx
    rcases x with _ | ⟨dd, n⟩
    · have hz : toMember crypto.members pub.2 id = none := hx'
      simp [zeroExtend, ZeroExtensionProgram.leaf, ZeroExtensionProgram.iface,
      ZeroExtensionSpec.vertex,
        ZeroExtensionSpec.Qyp, liftState, hz]
    obtain ⟨hdd, hsv⟩ := hx'
    subst hdd
    obtain ⟨i, hv⟩ := Option.isSome_iff_exists.mp hsv
    obtain ⟨hi, -, hf⟩ := toMember_some hv
    have hpn : HonestNode (projState crypto.members pub.2 cst).nodes i n :=
      projNodes_get_some hs hi (hf ▸ hx)
    have hA := hif i evt hpn.guard
    rw [HonestNode.get hpn hpn.guard] at hA
    simp only [zeroExtend, ZeroExtensionProgram.leaf,
      ZeroExtensionProgram.iface, ZeroExtensionSpec.vertex,
      ZeroExtensionSpec.Qyp, liftState, hv]
    simp only [liftState] at hpa
    simp only [memberCryptoOf, hpa]
    rw [← hf, filterCrypto_proj crypto hs hn _ _ hi]
    exact ⟨hA, fun qb he => (hq _ _ _ _ _ he).1 hA⟩

section
variable {PP Pub : Type}

theorem pubOf_of_agree (toPublicA : PP → Pub) (pub0 : Pub)
    {params : List (Option (ZeroExtensionProgram.Record PP Pub))}
    (h : ProofBuilder.Params.Agree
      (ZeroExtensionSpec.toPublic toPublicA) params)
    {j : Nat} {r : ZeroExtensionProgram.Record PP Pub}
      (hr : HonestNode params j r) :
    ZeroExtensionSpec.toPublic toPublicA r = pubOf toPublicA pub0 params := by
  obtain ⟨pub, hp⟩ := h
  have hsome : (firstPub toPublicA params).isSome := by
    unfold firstPub
    rw [List.findSome?_isSome_iff]
    exact ⟨some r, List.mem_of_getElem? hr, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨o, ho, hoq⟩ := List.exists_of_findSome?_eq_some hq
  rcases o with _ | r'
  · cases hoq
  simp only [Option.map_some, Option.some.injEq] at hoq
  obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem ho
  have h1 := hp k r' (by simp [HonestNode, List.getElem?_eq_getElem hk, hk'])
  have h2 := hp j r hr
  simp only [pubOf, hq, Option.getD_some]
  rw [h2, ← h1, hoq]

end

section
variable {d : Runtime.Members} {dA : Runtime.Directory}

theorem projNodes_initNodes {PP Pub N : Type} (init : Runtime.Initializer PP N)
    (params : List (Option
      (ZeroExtensionProgram.Record PP Pub))) : projNodes d dA
      (EnumeratedNetwork.initNodes (ZeroExtensionProgram.init init) params) =
      EnumeratedNetwork.initNodes init (projParams d dA params) := by
  apply List.ext_getElem?
  intro i
  rw [projNodes_getElem?, EnumeratedNetwork.initNodes_get]
  unfold projParams
  by_cases hi : i < dA.size
  · simp only [hi, ite_true, List.getElem?_ofFn,
        EnumeratedNetwork.initNodes_get]
    rcases params[toFull d dA i]? with _ | _ | r
    · rfl
    · rfl
    · rcases r with ⟨mem, p | pub⟩ <;> rfl
  · simp [hi, EnumeratedNetwork.initNodes_get]

theorem projSched_init (s : EnumeratedNetwork.Schedule) (n m : Nat)
    (h : EnumeratedNetwork.InitSched n s) :
    EnumeratedNetwork.InitSched m (projSched d dA s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs : s.signed = ∅ := Finset.card_eq_zero.1 h2
  have hp : s.pendingm = ∅ := Finset.card_eq_zero.1 h3
  have hd : ∀ k, k ∉ s.donet := by
    intro k hk
    have : s.donet.keys = ∅ := Finset.card_eq_zero.1 h4
    have := (Dafny.Map.mem_keys _ _).2 hk
    simp_all
  refine
      ⟨h1, by simp [projSched, projSigned, hs], by
               simp [projSched, projPending, hp], ?_⟩
  have : projDonet d dA s.donet = ∅ := by
    ext k
    rw [projDonet_get?]
    simp [hd]
  simp only [projSched, this]
  rfl

theorem honest_pres {N C NN : Type} (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (h : EnumeratedNetwork.Handler N C NN) (st : EnumeratedNetwork.State N)
    (tr : EnumeratedNetwork.Transition C NN)
    (hl : (EnumeratedNetwork.nextState crypto addr h st tr).nodes.length =
      st.nodes.length) (j : Nat) : (∃ x, st.nodes[j]? = some (some x)) ↔
      (∃ x, (EnumeratedNetwork.nextState crypto addr h st tr).nodes[j]? =
        some (some x)) := by
  by_cases hj : j < st.nodes.length
  · have hj' : j < (EnumeratedNetwork.nextState crypto addr h st tr).nodes.length :=
      hl ▸ hj
    have := ProofBuilderImplementation.nextState_is_some crypto h st tr j hj' hj
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj']
    rcases h1 : st.nodes[j] with _ | x <;>
      rcases h2 : (EnumeratedNetwork.nextState crypto addr h st tr).nodes[j] with
        _ | y <;>
      simp_all
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem projBase_global {C NN : Type} {tr : EnumeratedNetwork.Transition C NN}
    {g : EnumeratedNetwork.GlobalTransition} (hg : g ≠ .noop)
    (h : ZeroExtensionSpec.projBase d dA tr = .global g) : tr = .global g := by
  rcases tr with g' | ⟨dest, c, l⟩
  · simpa [ZeroExtensionSpec.projBase] using h
  · simp only [ZeroExtensionSpec.projBase] at h
    split at h
    · cases h
    · cases h; exact absurd rfl hg

theorem filter_projTr (hs : Sub dA d) {N C NN : Type}
    (cst : EnumeratedNetwork.State (ZeroExtensionProgram.Node N))
    (hn : NodesOk d dA cst.nodes) (ctr : EnumeratedNetwork.Transition C NN) :
    NetworkAbstraction.filterTransition (projState d dA cst)
      (projTr d dA cst ctr) = projTr d dA cst ctr := by
  unfold NetworkAbstraction.filterTransition
  rw [ite_eq_right]
  rintro ⟨hn', he⟩
  apply hn'
  simp only [projTr] at he
  have h1 := projBase_global (by decide) he
  have hT : EnumeratedNetwork.TickOk cst.sched cst.nodes.length := by
    unfold NetworkAbstraction.filterTransition at h1
    split_ifs at h1 with h2
    · cases h1
    · subst h1
      by_contra hc
      exact h2 ⟨hc, rfl⟩
  simp only [projState, projNodes_length]
  exact tickOk_proj hs _ (hn.1 ▸ hT)

end

section
variable {d : Runtime.Members} {dA : Runtime.Directory}

theorem fair_proj (hs : Sub dA d) {N C NN : Type}
    (cst : EnumeratedNetwork.State (ZeroExtensionProgram.Node N))
    (hn : NodesOk d dA cst.nodes) (ctr : EnumeratedNetwork.Transition C NN)
    (ct : EnumeratedNetwork.Task)
    (h : SimpleNetwork.Fair (liftTask d dA ct) cst ctr) :
    SimpleNetwork.Fair ct (projState d dA cst) (projTr d dA cst ctr) := by
  have hf : ∀ dest (c : C) (l : EnumeratedNetwork.LocalTransition NN),
      projTr d dA cst (.local_ dest c l) =
        ZeroExtensionSpec.projBase d dA (.local_ dest c l) := by
    intro dest c l
    simp [projTr, NetworkAbstraction.filterTransition]
  rcases ct with _ | _ | i | e
  · rcases ctr with (_ | _ | _) | ⟨dest, c, l⟩ <;>
      simp_all [SimpleNetwork.Fair, liftTask, projTr,
        NetworkAbstraction.filterTransition, ZeroExtensionSpec.projBase]
  · obtain ⟨hc, ht⟩ := h
    rcases ctr with (_ | _ | _) | ⟨dest, c, l⟩ <;>
      simp only [SimpleNetwork.Fair] at hc ⊢
    refine ⟨?_, ?_⟩
    · simp [projTr, NetworkAbstraction.filterTransition, ht,
      ZeroExtensionSpec.projBase]
    · simp only [projState, projNodes_length]
      exact tickOk_proj hs _ (hn.1 ▸ ht)
  · simp only [SimpleNetwork.Fair, liftTask] at h ⊢
    rintro ⟨hi, hd⟩
    simp only [projState, projNodes_length] at hi
    have := h ⟨hn.1 ▸ toFull_lt hs hi, fun hm => by
      have := hd ((mem_projDonet _ _).2 ⟨hi, hm⟩)
      simpa [projState, projSched, projDonet_get! _ hi] using this⟩
    rcases ctr with g | ⟨dest, c, l⟩
    · exact this.elim
    rcases l with _ | tm | _
    · exact this.elim
    · obtain ⟨rfl, h1, h2⟩ := this
      rw [hf]
      simp only [ZeroExtensionSpec.projBase, toMember_toFull hs hi,
        ZeroExtensionSpec.projLocal]
      refine ⟨trivial, h1, fun hm => ?_⟩
      have := h2 ((mem_projDonet _ _).1 hm).2
      simpa [projState, projSched, projDonet_get! _ hi] using this
    · exact this.elim
  · simp only [SimpleNetwork.Fair] at h ⊢
    intro he
    simp only [projState, projSched, projPending, Finset.mem_image,
      Finset.mem_filter] at he
    obtain ⟨e', ⟨he', hsome⟩, rfl⟩ := he
    obtain ⟨i, hv⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hi, -, hfi⟩ := toMember_some hv
    have hl : liftTask d dA (.messageF (projEvent d dA e')) = .messageF e' := by
      simp only [liftTask, projEvent, hv, Option.getD_some, hfi, srcBack_srcOf]
    rw [hl] at h
    have := h he'
    rcases ctr with g | ⟨dest, c, l⟩
    · exact this.elim
    rcases l with _ | _ | ⟨cr, src, msg, ps⟩
    · exact this.elim
    · exact this.elim
    · obtain ⟨rfl, h2, h3, h4, h5⟩ := this
      rw [hf]
      simp only [ZeroExtensionSpec.projBase, hv, ZeroExtensionSpec.projLocal,
        projEvent,
        Option.getD_some]
      exact ⟨trivial, h2, by rw [h3], h4, h5⟩

end

section Soundness
variable {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M} [DecidableEq M]

theorem facts (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes M)
    (params : List (Option (ZeroExtensionProgram.Record PP S.Pub)))
    (h : ProofBuilderImplementation.Ok t)
    (hadm : (zeroExtend t).Admits (crypto.directory addr) params)
    (hinv : Codec.Invertible codec) :
    let d := crypto.members
    let pub := treePub t params
    let dA := pub.2
    let cA := memberCrypto crypto dA
    let pA := projParams d dA params
    let vx := t.spec.vx
    let tspecA := ProofBuilder.abstractSpec vx.Tickp
      (ProofBuilder.InitAt pA (vx.Init (t.priv cA) pA))
      (vx.extra' cA codec (t.priv cA)) (vx.node' cA codec (t.priv cA))
      (vx.Fair cA codec (t.priv cA))
    let txA := ProofBuilder.CrossInvar cA vx.Tickp (vx.Qyp cA codec (t.priv cA))
      t.prog.iface
    Sub dA d ∧ AddrSub dA (crypto.directory addr) ∧ params.length = d.size ∧
    (∀ j r, HonestNode params j r →
      ((∃ p, r.role = .inl p) ↔ (toMember d dA j).isSome)) ∧
    (∀ j r,
      HonestNode params j r → ZeroExtensionSpec.toPublic S.toPublic r = pub) ∧
    Equivalence_.Relation vx.Eqvqy ∧
    ProofBuilder.QueryValidCompatible vx.Eqvqy (vx.Qyp cA codec (t.priv cA)) ∧
    NetworkAbstraction.SoundnessConditionsP cA (memberCryptoAddr crypto dA) codec vx.Eqvctx pA (t.ref cA (memberCryptoAddr crypto dA) pA)
      (ProofBuilder.networkProgram t.prog) tspecA txA
      (ProofBuilder.ContextStepAt t.ContextStep cA codec (t.priv cA)) := by
  intro d pub dA cA pA vx tspecA txA
  obtain ⟨hpok, hlen, hs, ha, hmem, hadmA⟩ := hadm
  obtain ⟨hrel, -, hqvc, hsc⟩ := h.2.2.2 cA (memberCryptoAddr crypto dA) codec pA ⟨hadmA, hinv⟩
  exact ⟨hs, ha, hlen, hmem, fun j r hr => pubOf_of_agree _ _ hpok hr, hrel, hqvc,
    hsc⟩

theorem zero_step (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes M)
    (params : List (Option (ZeroExtensionProgram.Record PP S.Pub)))
    (h : ProofBuilderImplementation.Ok t)
    (hadm : (zeroExtend t).Admits (crypto.directory addr) params)
    (hinv : Codec.Invertible codec)
    (cst : EnumeratedNetwork.State (ZeroExtensionProgram.Node N))
    (ctr : EnumeratedNetwork.Transition S.Context NN) :
    let r := zeroExtensionRefinement t crypto addr params codec
    let vz := (zeroExtend t).spec.vx
    let pc := (zeroExtend t).priv crypto
    let atr := NetworkAbstraction.interpretTransition r.tr cst ctr
    let cst' := EnumeratedNetwork.nextState crypto
      addr (ZeroExtensionProgram.handle t.prog.handle codec) cst ctr
    r.Invar cst →
    ProofBuilder.ContextStepAt (zeroExtend t).ContextStep crypto codec pc
      (r.st cst) atr →
    r.Invar cst' ∧
    r.st cst' = ProofBuilder.next vz.Tickp (vz.extra' crypto codec pc)
      (vz.node' crypto codec pc) (r.st cst) atr := by
  intro r vz pc atr cst' hI hc
  obtain ⟨hs, ha, hlen, hmem, hpub, hrel, hqvc, hsemi, hioi, hion, hphv⟩ :=
    facts t crypto (addr := addr) codec params h hadm hinv
  obtain ⟨hIA, hXA, hN⟩ := hI
  obtain ⟨hN', hπ⟩ := step_proj crypto rfl hs ha t.prog.handle codec cst hN ctr
  have hf := filter_projTr hs cst hN ctr
  have hla : ((t.ref (memberCrypto crypto (treePub t params).2)
        (memberCryptoAddr crypto (treePub t params).2)
      (projParams crypto.members (treePub t params).2 params) codec).st
        (projState crypto.members (treePub t params).2 cst)).nodes.length =
      (treePub t params).2.size := by
    rw [← hXA.1]; simp [projState]
  have hpa :=
      projAbs_liftState (S := S) hs (treePub t params) rfl cst.nodes _ hla
  have hcA : ProofBuilder.ContextStepAt t.ContextStep
      (memberCrypto crypto (treePub t params).2) codec
      (t.priv (memberCrypto crypto (treePub t params).2))
      ((t.ref (memberCrypto crypto (treePub t params).2)
        (memberCryptoAddr crypto (treePub t params).2)
        (projParams crypto.members (treePub t params).2 params) codec).st
          (projState crypto.members (treePub t params).2 cst))
      (NetworkAbstraction.interpretTransition
        (t.ref (memberCrypto crypto (treePub t params).2)
        (memberCryptoAddr crypto (treePub t params).2)
          (projParams crypto.members (treePub t params).2 params) codec).tr
        (projState crypto.members (treePub t params).2 cst)
        (projTr crypto.members (treePub t params).2 cst ctr)) := by
    have :=
      (ZeroExtensionSpec.contextStepAt t.ContextStep crypto codec pc _ _).1 hc
    simp only [r, zeroExtensionRefinement, memberCryptoOf,
      liftState] at this hpa
    rw [hpa] at this
    simp only [NetworkAbstraction.interpretTransition, hf]
    exact this
  obtain ⟨hIA', hEq⟩ := hsemi.2.2.1 _ _ ⟨hcA, hIA⟩
  have hXA' := hion _ _ ⟨hIA, hXA, hcA⟩
  simp only [ProgramCodec.program, ProofBuilder.networkProgram,
    SimpleNetwork.spec, EnumeratedNetwork.next,
      NetworkAbstraction.innerSemirefinement,
    SimpleInductive.withCond, NetworkAbstraction.innerRefinement]
      at hIA' hEq hXA'
  rw [← hπ] at hIA' hEq
  simp only [AbstractNetwork.nextHelper, NetworkAbstraction.interpretState,
    NetworkAbstraction.interpretTransition, hf, EnumeratedNetwork.next] at hXA'
  rw [← hπ] at hXA'
  simp only [NetworkAbstraction.interpretTransition, hf] at hEq
  rw [← hEq] at hXA'
  refine ⟨⟨hIA', hXA', hN'⟩, ?_⟩
  simp only [r, zeroExtensionRefinement]
  rw [hEq]
  have hc' : ∀ j, toMember crypto.members (treePub t params).2 j = none →
      ((∃ x : ZeroExtensionProgram.Node N, cst.nodes[j]? = some (some x)) ↔
        (∃ x : ZeroExtensionProgram.Node N, cst'.nodes[j]? = some (some x))) :=
    fun j _ => honest_pres crypto _ cst ctr (hN'.1.trans hN.1.symm) j
  exact next_lift t.spec.vx crypto codec
    (fun dA => t.priv
      (memberCrypto crypto dA)) hs cst.nodes cst'.nodes hc' _ hla
    atr

theorem honestNodes_initNodes {P Nd : Type} (init : Runtime.Initializer P Nd)
    (params : List (Option P)) :
    EnumeratedNetwork.honestNodes (EnumeratedNetwork.initNodes init params) =
      EnumeratedNetwork.honestNodes params := by
  apply List.ext_getElem?
  intro i
  simp only [EnumeratedNetwork.honestNodes, List.getElem?_map,
    EnumeratedNetwork.initNodes_get]
  rcases params[i]? with _ | _ | p <;> rfl

theorem seatsOk_lift {E Pub Nd CN : Type} {d : Runtime.Members}
    (pub : Pub × Runtime.Directory)
      (cN : List (Option (ZeroExtensionProgram.Node CN)))
    (a : ProofBuilder.AbstractState E Nd) :
    SeatsOk d pub.2 (liftState d pub cN a).nodes := by
  refine ⟨by simp [liftState], fun j s hj => ?_⟩
  simp only [liftState] at hj
  rw [liftNodes_getElem?] at hj
  split_ifs at hj with hjl
  · rcases hv : toMember d pub.2 j with _ | i
    · simp only [hv] at hj
      split at hj
      · simp only [Option.some.injEq] at hj
        subst hj
        simp
      · cases hj
    · simp only [hv] at hj
      rcases ha : a.nodes[i]? with _ | _ | n <;> rw [ha] at hj <;>
        simp at hj
      subst hj
      simp

theorem zero_init (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes M)
    (params : List (Option (ZeroExtensionProgram.Record PP S.Pub)))
    (h : ProofBuilderImplementation.Ok t)
    (hadm : (zeroExtend t).Admits (crypto.directory addr) params)
    (hinv : Codec.Invertible codec)
    (cst : EnumeratedNetwork.State (ZeroExtensionProgram.Node N))
    (hI : EnumeratedNetwork.Init
      (ZeroExtensionProgram.init t.prog.init) params cst) :
    let r := zeroExtensionRefinement t crypto addr params codec
    let vz := (zeroExtend t).spec.vx
    let pc := (zeroExtend t).priv crypto
    r.Invar cst ∧
    ProofBuilder.Init codec (ProofBuilder.InitAt params (vz.Init pc params))
      (r.st cst) ∧
    ProofBuilder.CrossInvar crypto vz.Tickp (vz.Qyp crypto codec pc)
      (zeroExtend t).prog.iface codec cst (r.st cst) := by
  intro r vz pc
  obtain ⟨hs, ha, hlen, hmem, hpub, hrel, hqvc, hsemi, hioi, hion, hphv⟩ :=
    facts t crypto (addr := addr) codec params h hadm hinv
  obtain ⟨hsch, hnodes⟩ := hI
  have hIA : EnumeratedNetwork.Init t.prog.init
      (projParams crypto.members (treePub t params).2 params)
      (projState crypto.members (treePub t params).2 cst) := by
    refine ⟨projSched_init _ _ _ hsch, ?_⟩
    simp only [projState, hnodes, projNodes_initNodes]
  have hN : NodesOk crypto.members (treePub t params).2 cst.nodes := by
    refine ⟨by rw [hnodes]; simp [EnumeratedNetwork.initNodes, hlen], ?_⟩
    intro j x hx
    rw [hnodes, EnumeratedNetwork.initNodes_get] at hx
    rcases hp : params[j]? with _ | _ | rec <;> rw [hp] at hx <;>
      simp only [Option.map_none, Option.map_some, Option.some.injEq,
        reduceCtorEq] at hx
    subst hx
    have hm := hmem j rec hp
    rcases hrole : rec.role with p | pb
    · have hpb := congrArg Prod.snd (hpub j rec hp)
      simp only [ZeroExtensionSpec.toPublic] at hpb
      simp only [ZeroExtensionProgram.init, hrole]
      exact ⟨hpb, hm.1 ⟨p, hrole⟩⟩
    · simp only [ZeroExtensionProgram.init, hrole]
      rcases hv : toMember crypto.members (treePub t params).2 j with _ | i
      · rfl
      · have := hm.2 (by simp [hv])
        obtain ⟨p, hp'⟩ := this
        rw [hrole] at hp'
        cases hp'
  obtain ⟨hIA0, hAI⟩ := hsemi.2.1 _ hIA
  have hXA := hioi _ ⟨hIA, hIA.1⟩
  have hla : ((t.ref (memberCrypto crypto (treePub t params).2)
        (memberCryptoAddr crypto (treePub t params).2)
      (projParams crypto.members (treePub t params).2 params) codec).st
        (projState crypto.members (treePub t params).2 cst)).nodes.length =
      (treePub t params).2.size := by
    rw [← hXA.1]; simp [projState]
  have hpa :=
      projAbs_liftState (S := S) hs (treePub t params) rfl cst.nodes _ hla
  have hXZ := crossInvar_lift t crypto codec hs cst hN _ hXA hqvc
  refine ⟨⟨hIA0, hXA, hN⟩, ⟨hAI.1, ?_, ?_⟩, hXZ⟩
  · simp only [r, zeroExtensionRefinement] at hXZ ⊢
    rw [← hXZ.2.1, hnodes]
    exact honestNodes_initNodes _ _
  · refine ⟨fun i p hp => hpub i p hp, rfl, seatsOk_lift _ _ _, ?_⟩
    simp only [r, zeroExtensionRefinement] at hpa ⊢
    rw [hpa]
    exact hAI.2

theorem zero_task (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes M)
    (params : List (Option (ZeroExtensionProgram.Record PP S.Pub)))
    (h : ProofBuilderImplementation.Ok t)
    (hadm : (zeroExtend t).Admits (crypto.directory addr) params)
    (hinv : Codec.Invertible codec) (atask : ProofBuilder.AbstractTask S.Task)
    (cst : EnumeratedNetwork.State (ZeroExtensionProgram.Node N))
    (ctr : EnumeratedNetwork.Transition S.Context NN) :
    let r := zeroExtensionRefinement t crypto addr params codec
    let vz := (zeroExtend t).spec.vx
    let pc := (zeroExtend t).priv crypto
    let atr := NetworkAbstraction.interpretTransition r.tr cst ctr
    let cst' := EnumeratedNetwork.nextState crypto
      addr (ZeroExtensionProgram.handle t.prog.handle codec) cst ctr
    r.Invar cst →
    ProofBuilder.ContextStepAt (zeroExtend t).ContextStep crypto codec pc
      (r.st cst) atr →
    ProofBuilder.Fair vz.Tickp (vz.Fair crypto codec pc) atask (r.st cst) atr ∨
    r.Less (r.measure atask cst').1 (r.measure atask cst).1 ∨
    (¬ SimpleNetwork.Fair (r.measure atask cst).2 cst ctr ∧
      (r.measure atask cst).1 = (r.measure atask cst').1 ∧
      (r.measure atask cst).2 = (r.measure atask cst').2) := by
  intro r vz pc atr cst' hI hc
  obtain ⟨hs, ha, hlen, hmem, hpub, hrel, hqvc, hsemi, hioi, hion, hphv⟩ :=
    facts t crypto (addr := addr) codec params h hadm hinv
  obtain ⟨hIA, hXA, hN⟩ := hI
  obtain ⟨hN', hπ⟩ := step_proj crypto rfl hs ha t.prog.handle codec cst hN ctr
  have hf := filter_projTr hs cst hN ctr
  have hla : ((t.ref (memberCrypto crypto (treePub t params).2)
        (memberCryptoAddr crypto (treePub t params).2)
      (projParams crypto.members (treePub t params).2 params) codec).st
        (projState crypto.members (treePub t params).2 cst)).nodes.length =
      (treePub t params).2.size := by
    rw [← hXA.1]; simp [projState]
  have hpa :=
      projAbs_liftState (S := S) hs (treePub t params) rfl cst.nodes _ hla
  have hcA : ProofBuilder.ContextStepAt t.ContextStep
      (memberCrypto crypto (treePub t params).2) codec
      (t.priv (memberCrypto crypto (treePub t params).2))
      ((t.ref (memberCrypto crypto (treePub t params).2)
        (memberCryptoAddr crypto (treePub t params).2)
        (projParams crypto.members (treePub t params).2 params) codec).st
          (projState crypto.members (treePub t params).2 cst))
      (NetworkAbstraction.interpretTransition
        (t.ref (memberCrypto crypto (treePub t params).2)
        (memberCryptoAddr crypto (treePub t params).2)
          (projParams crypto.members (treePub t params).2 params) codec).tr
        (projState crypto.members (treePub t params).2 cst)
        (projTr crypto.members (treePub t params).2 cst ctr)) := by
    have :=
      (ZeroExtensionSpec.contextStepAt t.ContextStep crypto codec pc _ _).1 hc
    simp only [r, zeroExtensionRefinement, memberCryptoOf,
      liftState] at this hpa
    rw [hpa] at this
    simp only [NetworkAbstraction.interpretTransition, hf]
    exact this
  have hT := hsemi.2.2.2 atask _ _ ⟨hcA, hIA⟩
  simp only [ProgramCodec.program, ProofBuilder.networkProgram,
    SimpleNetwork.spec, EnumeratedNetwork.next,
    NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
    NetworkAbstraction.innerRefinement] at hT
  rw [← hπ] at hT
  simp only [NetworkAbstraction.interpretTransition, hf] at hT
  simp only [r, zeroExtensionRefinement]
  rcases hT with hT | hT | ⟨hT1, hT2, hT3⟩
  · left
    rcases atask with _ | _ | tk
    · simp only [ProofBuilder.abstractSpec, ProofBuilder.Fair] at hT ⊢
      split at hT
      · rename_i heq
        have := projBase_global (by decide) heq
        simp only [atr, NetworkAbstraction.interpretTransition, this]
      · exact hT.elim
    · simp only [ProofBuilder.abstractSpec, ProofBuilder.Fair] at hT ⊢
      obtain ⟨hT1, hT2⟩ := hT
      refine ⟨?_, ?_⟩
      · split at hT1
        · rename_i heq
          have := projBase_global (by decide) heq
          simp only [atr, NetworkAbstraction.interpretTransition, this]
        · exact hT1.elim
      · simp only [vz, zeroExtend, ZeroExtensionSpec.vertex]
        simp only [liftState] at hpa ⊢
        rw [hpa]
        exact hT2
    · simp only [ProofBuilder.abstractSpec, ProofBuilder.Fair] at hT ⊢
      simp only [vz, zeroExtend, ZeroExtensionSpec.vertex, memberCryptoOf]
      simp only [liftState] at hpa ⊢
      rw [hpa]
      exact hT
  · exact Or.inr (Or.inl hT)
  · refine Or.inr
        (Or.inr ⟨fun hF => hT1 (fair_proj hs cst hN ctr _ hF), ?_, ?_⟩)
    · exact hT2
    · simp only [hT3]
      rfl

theorem filterSys_w {NN : Type} (crypto : Cryptosystem NN)
    (D : Runtime.Directory) (F : Finset PublicKey) (hF : F ⊆ D.keys)
    (h : List Bool) (s s2 : Finset Envelope) (time : Time) :
    ZeroExtensionProgram.filterSys F
        ({ EnumeratedNetwork.procedures crypto h s time with
            verify := EnumeratedNetwork.verifyKey crypto h s2 } :
          Runtime.Procedures Buffer LazySignature) =
      { EnumeratedNetwork.procedures (wCrypto crypto D)
          (wHonest crypto.members D F h)
            (wSigned crypto.members D F s) time with
        verify := EnumeratedNetwork.verifyKey (wCrypto crypto D)
          (wHonest crypto.members D F h)
            (wSigned crypto.members D F s2) } := by
  simp only [ZeroExtensionProgram.filterSys, EnumeratedNetwork.procedures,
    verifyKey_w crypto D F hF, wCrypto_hash]

theorem filterSys_w' {NN : Type} (crypto : Cryptosystem NN)
    (D : Runtime.Directory) (F : Finset PublicKey) (hF : F ⊆ D.keys)
    (h : List Bool) (s : Finset Envelope) (time : Time) :
    ZeroExtensionProgram.filterSys F
      (EnumeratedNetwork.procedures crypto h s time) =
      EnumeratedNetwork.procedures (wCrypto crypto D)
        (wHonest crypto.members D F h) (wSigned crypto.members D F s)
        time := by
  simp only [ZeroExtensionProgram.filterSys, EnumeratedNetwork.procedures,
    verifyKey_w crypto D F hF, wCrypto_hash]

theorem zero_handleValid (t : ProofBuilder.Tree N NN O S)
    (h : ProofBuilderImplementation.Ok t) (hA : Admissible t)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (hinv : Codec.Invertible codec) : NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program (ProofBuilder.networkProgram (zeroExtend t).prog)
        codec).handle crypto codec (zeroExtend t).spec.vx.Eqvctx := by
  intro node inputb ctx honest signed time
  rcases node with _ | ⟨dN, n⟩
  · simp [NetworkAbstraction.ProgramHandleValidAt, ProgramCodec.program,
      ProofBuilder.networkProgram, zeroExtend, ZeroExtensionProgram.leaf,
      ZeroExtensionProgram.handle,
        NetworkAbstraction.TransmissionEncodingValidBuffer]
  · obtain ⟨D, pD, hsub, hadmD⟩ := hA dN.keys
    obtain ⟨-, -, -, hscD⟩ := h.2.2.2 (wCrypto crypto D) D.addr codec pD ⟨hadmD, hinv⟩
    have := hscD.2.2.2 n inputb ctx (wHonest crypto.members D dN.keys honest)
      (wSigned crypto.members D dN.keys signed) time
    simp only [NetworkAbstraction.ProgramHandleValidAt, ProgramCodec.program,
      ProofBuilder.networkProgram] at this ⊢
    obtain ⟨a1, a2, a3, a4⟩ := this
    simp only [zeroExtend, ZeroExtensionProgram.leaf,
      ZeroExtensionProgram.handle,
      filterSys_w' crypto D dN.keys hsub, filterSys_w crypto D dN.keys hsub]
    refine ⟨?_, a2, ?_, fun he => ?_⟩
    · rw [a1]
    · simp only [EnumeratedNetwork.procedures, wSigned_signedFilter] at a3 ⊢
      rw [a3]
    · rw [a4 he]

theorem zero_queryEquivalence (t : ProofBuilder.Tree N NN O S)
    (h : ProofBuilderImplementation.Ok t) (hA : Admissible t)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (hinv : Codec.Invertible codec) :
    ProofBuilder.QueryEquivalence crypto codec (zeroExtend t).spec.vx.Eqvqy
      (zeroExtend t).prog.iface := by
  intro node evt honest signed time
  rcases node with _ | ⟨dN, n⟩
  · simp [ProofBuilder.QueryEquivalenceAt, zeroExtend,
    ZeroExtensionProgram.leaf,
      ZeroExtensionProgram.iface, ZeroExtensionSpec.vertex, optEqv]
  · obtain ⟨D, pD, hsub, hadmD⟩ := hA dN.keys
    obtain ⟨-, hqe, -, -⟩ := h.2.2.2 (wCrypto crypto D) D.addr codec pD ⟨hadmD, hinv⟩
    have := hqe n evt (wHonest crypto.members D dN.keys honest)
      (wSigned crypto.members D dN.keys signed) time
    simp only [ProofBuilder.QueryEquivalenceAt] at this ⊢
    simp only [EnumeratedNetwork.procedures] at this
    simp only [zeroExtend, ZeroExtensionProgram.leaf,
      ZeroExtensionProgram.iface, ZeroExtensionSpec.vertex,
      optEqv, ZeroExtensionProgram.filterCrypto, EnumeratedNetwork.procedures,
      ← verifyKey_w crypto D dN.keys hsub, wSigned_signedFilter]
    exact this

omit [DecidableEq M] in
theorem inertUnderTimeout_zero (t : ProofBuilder.Tree N NN O S)
    (h : JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram t.prog)) :
    JoinNetwork.InertUnderTimeout
      (ProofBuilder.networkProgram (zeroExtend t).prog) := by
  intro codec r input hto
  rcases r with ⟨mem, p | pub⟩
  · have :=
      h codec p
        { input with sys := ZeroExtensionProgram.filterSys mem.keys input.sys }
      hto
    simp only [ProofBuilder.networkProgram] at this ⊢
    simp only [zeroExtend, ZeroExtensionProgram.leaf, ZeroExtensionProgram.init,
      ZeroExtensionProgram.handle, this]
  · simp [ProofBuilder.networkProgram, zeroExtend, ZeroExtensionProgram.leaf,
      ZeroExtensionProgram.init, ZeroExtensionProgram.handle]

omit [DecidableEq M] in
theorem emptyIsInit_zero (t : ProofBuilder.Tree N NN O S) :
    JoinNetwork.EmptyIsInit
      (ProofBuilder.networkProgram (zeroExtend t).prog) := by
  intro r node h
  simp [ProofBuilder.networkProgram, zeroExtend, ZeroExtensionProgram.leaf] at h

theorem build_zeroExtend (t : ProofBuilder.Tree N NN O S)
    (h : ProofBuilderImplementation.Ok t) (hA : Admissible t) :
    ProofBuilderImplementation.Ok (zeroExtend t) := by
  refine ⟨h.1, inertUnderTimeout_zero t h.2.1, emptyIsInit_zero t, ?_⟩
  intro crypto addr codec params ⟨hadm, hinv⟩
  obtain ⟨hs, ha, hlen, hmem, hpub, hrel, hqvc, hsemi, hioi, hion, hphv⟩ :=
    facts t crypto (addr := addr) codec params h hadm hinv
  refine ⟨optEqv_relation hrel, zero_queryEquivalence t h hA crypto codec hinv,
    qyp_compatible _ hrel _ _ _, ?_⟩
  refine ⟨⟨hsemi.1, ?_, ?_, ?_⟩, ?_, ?_,
    zero_handleValid t h hA crypto codec hinv⟩
  · intro cst hI
    obtain ⟨h1, h2, -⟩ := zero_init t crypto codec params h hadm hinv cst hI
    exact ⟨h1, h2⟩
  · rintro cst ctr ⟨hc, hI⟩
    exact zero_step t crypto codec params h hadm hinv cst ctr hI hc
  · rintro atask cst ctr ⟨hc, hI⟩
    exact zero_task t crypto codec params h hadm hinv atask cst ctr hI hc
  · rintro cst ⟨hI, -⟩
    exact (zero_init t crypto codec params h hadm hinv cst hI).2.2
  · rintro cst ctr ⟨hI, -, hc⟩
    obtain ⟨hI', hst⟩ :=
        zero_step t crypto codec params h hadm hinv cst ctr hI hc
    simp only [AbstractNetwork.nextHelper, NetworkAbstraction.interpretState,
      NetworkAbstraction.interpretTransition, ProgramCodec.program,
      ProofBuilder.networkProgram, NetworkAbstraction.next_filterTransition]
    simp only [NetworkAbstraction.interpretTransition] at hst
    obtain ⟨-, hXA', hN'⟩ := hI'
    have hX : ProofBuilder.CrossInvar crypto (zeroExtend t).spec.vx.Tickp
        ((zeroExtend t).spec.vx.Qyp crypto codec ((zeroExtend t).priv crypto))
        (zeroExtend t).prog.iface codec
        (EnumeratedNetwork.nextState crypto
          addr (ZeroExtensionProgram.handle t.prog.handle codec) cst ctr)
        ((zeroExtensionRefinement t crypto addr params codec).st
          (EnumeratedNetwork.nextState crypto
            addr (ZeroExtensionProgram.handle t.prog.handle codec) cst ctr)) :=
      crossInvar_lift t crypto codec hs _ hN' _ hXA' hqvc
    rw [hst] at hX
    exact hX

end Soundness

noncomputable def directoryOf (K : Finset PublicKey) : Runtime.Directory :=
  { keys := K, addr := ((Finset.equivFin K).toEmbedding.trans
      Fin.valEmbedding).trans (Infinite.natEmbedding String) }

theorem admissible_of {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M}
    (t : ProofBuilder.Tree N NN O S)
    (h : ∀ D : Runtime.Directory, ∃ params, t.Admits D params) :
    Admissible t := fun K =>
  let ⟨params, hp⟩ := h (directoryOf K)
  ⟨directoryOf K, params, subset_refl _, hp⟩

end ProofBuilderZeroExtension
