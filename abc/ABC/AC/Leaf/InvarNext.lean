import ABC.AC.Leaf.InvarStep

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.ACRemoveNetwork

theorem invar_local {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (hI : Invar crypto addr codec params st) (dest : NodeID)
    (ctx : ACAPI.Context) (l : Network.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes dest n) : Invar crypto addr codec params
      (Network.nextState crypto addr (handler codec) st
          (.local_ dest ctx l)) := by
  have hd := hn.lt
  have hN := hI.nodes dest n hn
  have hpar := hI.params_eq dest n hn
  have hsize : n.params.size = params.length := hpar.2.1
  have hid : n.params.id = dest := hpar.2.2
  have hdir : crypto.directory addr = n.params.dir.dir := hpar.1.symm
  have hidlt : n.params.id < n.params.size := by
    rw [hid, hsize, ← hI.length]; exact hd
  have hkept := ABCLemmas.pending_kept crypto addr (handler codec) st
    (.local_ dest ctx l)
  have heq :=
      ABCLemmas.nextState_ok crypto addr (handler codec) st dest ctx l n hn
  have hF := step_facts codec n (inpAt crypto st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l))) hN.light_confirmed
  have hok := step_nodeOk crypto hinv params st hI dest n hn ctx
    (Network.transitionEvent crypto (.local_ dest ctx l))
  have hbuf := mem_buf codec n (inpAt crypto st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l))) rfl rfl rfl rfl
  have hsubtx := subTx_mem codec n (inpAt crypto st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l))) rfl rfl rfl
  have hwaketx := wakeTx_mem codec n (inpAt crypto st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l))) rfl rfl rfl
  have hlighttx := lightTx_mem codec n (inpAt crypto st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l))) rfl rfl rfl
  have hfulltx := fullTx_mem codec n (inpAt crypto st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l))) rfl rfl rfl
  have hdsub := delivers_submit crypto hinv st hI dest ctx l n hn
  have hdlight := delivers_light crypto hinv st hI dest ctx l n hn
  have hdfull := delivers_full crypto hinv st hI dest ctx l n hn
  have hdnot := delivers_notify crypto (codec := codec) st dest ctx l n
  simp only [after] at hdsub hdlight hdfull hdnot
  have hctx : (inpAt crypto st ctx
      (Network.transitionEvent crypto (.local_ dest ctx l))).ctx = ctx := rfl
  rw [hctx] at hsubtx
  have hcomb : (ninp n (inpAt crypto st ctx
      (Network.transitionEvent crypto
          (.local_ dest ctx l)))).sys.threshold.combine
      = Network.combine crypto (Network.honestNodes st.nodes) st.sched.shared :=
    inp_combine hI hn ctx _
  rw [hcomb] at hlighttx
  generalize hst' : Network.nextState crypto addr (handler codec) st
    (.local_ dest ctx l) = st' at hkept heq
  generalize hr : handler codec n (inpAt crypto st ctx
    (Network.transitionEvent crypto (.local_ dest ctx l))) = r at *
  obtain ⟨n', B⟩ := r
  simp only at hF hok hbuf hsubtx hwaketx hlighttx hfulltx hdsub hdlight
  simp only at hdfull hdnot heq
  have hnodes : st'.nodes = st.nodes.set dest (some n') := by rw [heq]
  have hsig :
      st'.sched.signed = st.sched.signed ∪ Network.sealMessages B dest :=
    by rw [heq, ABCLemmas.sched_signed]
  have hshd : st'.sched.shared = st.sched.shared ∪ Network.sealShares B dest :=
    by rw [heq, ABCLemmas.sched_shared]
  have hnew : ∀ k < n.params.size, ∀ msg sigs,
      (⟨n.params.dir.address! k, msg, sigs⟩ : Network.Transmission) ∈ B →
      Network.MessageEvent.mk k dest msg sigs ∈ st'.sched.pendingm := by
    intro k hk msg sigs htx
    rw [heq]
    exact ABCLemmas.mem_pending_transmit crypto addr _ _ B dest n.params.dir
      hdir k hk msg sigs htx
  have hset : ∀ i m, HonestNode st'.nodes i m ↔
      (i = dest ∧ m = n') ∨ (i ≠ dest ∧ HonestNode st.nodes i m) := by
    intro i m; rw [hnodes]; exact ABCLemmas.honestNode_set hd
  have hhon : Network.honestNodes st'.nodes = Network.honestNodes st.nodes := by
    rw [hnodes]; exact ABCLemmas.honest_set hn
  have hlen : st'.nodes.length = st.nodes.length := by
    rw [hnodes, List.length_set]
  have hsigsub : st.sched.signed ⊆ st'.sched.signed := by
    rw [hsig]; exact Finset.subset_union_left
  have hshdsub : st.sched.shared ⊆ st'.sched.shared := by
    rw [hshd]; exact Finset.subset_union_left
  have back : ∀ i m, HonestNode st'.nodes i m →
      (i = dest ∧ m = n') ∨ (i ≠ dest ∧ HonestNode st.nodes i m) :=
    fun i m h => (hset i m).1 h
  have hdl_dest : ∀ e, ABCLemmas.Delivers (.local_ dest ctx l) e →
      e.dest = dest :=
    fun e h => by
      rcases l with _ | ⟨src, msg, presigs⟩
      · exact h.elim
      · exact h.1.symm
  have hlt : ∀ i m, HonestNode st'.nodes i m → i < n.params.size := by
    intro i m h
    have := h.lt
    rw [hlen, hI.length, ← hsize] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; exact hI.length
  · intro i m hm
    rcases back i m hm with ⟨rfl, rfl⟩ | ⟨-, hm⟩
    · rw [hF.params]; exact hpar
    · exact hI.params_eq i m hm
  ·
    intro i msg m he hm
    rw [hsig, Finset.mem_union] at he
    rcases back i m hm with ⟨rfl, rfl⟩ | ⟨hne, hm⟩
    · rcases he with he | he
      · obtain ⟨v, hv, rfl⟩ := hI.signed _ _ _ he hn
        exact ⟨v, hF.submitted v hv, rfl⟩
      · rw [Network.mem_sealMessages] at he
        obtain ⟨-, tx, htx, hs⟩ := he
        rcases hbuf tx htx with ⟨v, d, hs0, hc, rfl⟩ | h0
        · simp only [subTx, List.mem_cons, Network.LazySignature.sig.injEq,
            List.not_mem_nil, or_false, reduceCtorEq] at hs
          exact ⟨v, hF.submitted_offer v hs0 hc, by rw [hs, hid]⟩
        · rw [h0] at hs; cases hs
    · rcases he with he | he
      · exact hI.signed _ _ _ he hm
      · exact absurd ((Network.mem_sealMessages _ _ _).1 he).1 hne
  ·
    intro i m v hm hv
    rcases back i m hm with ⟨rfl, rfl⟩ | ⟨-, hm⟩
    · cases hs0 : n.submitted with
      | some w =>
        rw [hF.submitted w hs0] at hv
        obtain rfl := Option.some.inj hv
        obtain ⟨h1, h2⟩ := hI.submitted _ _ _ hn hs0
        exact ⟨hsigsub h1, hshdsub h2⟩
      | none =>
        have hc := hF.submitted_new v hs0 hv
        have htx := hsubtx v hs0 hc i (by rw [hsize, ← hI.length]; exact hd)
        rw [hsig, hshd, Finset.mem_union, Finset.mem_union,
          Network.mem_sealMessages, Network.mem_sealShares]
        refine ⟨Or.inr ⟨rfl, _, htx, ?_⟩, Or.inr ⟨rfl, _, htx, ?_⟩⟩ <;>
          simp [subTx, hid]
    · obtain ⟨h1, h2⟩ := hI.submitted _ _ _ hm hv
      exact ⟨hsigsub h1, hshdsub h2⟩
  ·
    intro i m hm
    rw [hhon]
    rcases back i m hm with ⟨rfl, rfl⟩ | ⟨-, hm⟩
    · exact hok.mono hsigsub hshdsub
    · exact (hI.nodes i m hm).mono hsigsub hshdsub
  ·
    intro j nj v k nk hj hsv hk hkc hks
    have hold : (∃ nj0, HonestNode st.nodes j nj0 ∧ nj0.submitted = some v) ∨
        (j = dest ∧ n.submitted = none ∧ ctx.submit () = some v) := by
      rcases back j nj hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
      · cases hs0 : n.submitted with
        | some w =>
          rw [hF.submitted w hs0] at hsv
          left; exact ⟨n, hn, hs0.trans hsv⟩
        | none => right; exact ⟨rfl, rfl, hF.submitted_new v hs0 hsv⟩
      · left; exact ⟨nj, hj, hsv⟩
    rcases hold with ⟨nj0, hj0, hsv0⟩ | ⟨rfl, hs0, hc⟩
    · have hjs : j < n.params.size := by rw [hsize, ← hI.length]; exact hj0.lt
      obtain ⟨hsg, hsh⟩ := hI.submitted _ _ _ hj0 hsv0
      rcases back k nk hk with ⟨rfl, rfl⟩ | ⟨hne, hk⟩
      · have hc0 : n.confirmed = none := by
          cases h0 : n.confirmed with
          | none => rfl
          | some w => rw [hF.confirmed w h0] at hkc; cases hkc
        have hs0 : ACImplementation.hasSubmit n.submits j v = false := by
          cases h0 : ACImplementation.hasSubmit n.submits j v with
          | false => rfl
          | true =>
            obtain ⟨s, hs, h1, h2⟩ := (hasSubmit_iff _ _ _).1 h0
            have :=
                (hasSubmit_iff nk.submits j v).2 ⟨s, hF.submits s hs, h1, h2⟩
            rw [hks] at this; cases this
        have he := hI.pendSubmit j nj0 v k n hj0 hsv0 hn hc0 hs0
        refine hkept _ he fun hdl => ?_
        have := hdsub j v hdl hc0 hs0 hjs hsg hsh
        rw [hks] at this; cases this
      · have he := hI.pendSubmit j nj0 v k nk hj0 hsv0 hk hkc hks
        exact hkept _ he fun hdl => hne (hdl_dest _ hdl)
    · have htx := hsubtx v hs0 hc k (hlt k nk hk)
      have := hnew k (hlt k nk hk) _ _ htx
      simpa [subTx, submitEvent, hid] using this
  ·
    intro k nk hk hc hnf
    rcases back k nk hk with ⟨rfl, rfl⟩ | ⟨hne, hk⟩
    · cases h0 : n.confirmed with
      | some w =>
        have hnf0 : n.notified = false := by
          cases h1 : n.notified with
          | false => rfl
          | true => rw [hF.notified h1] at hnf; cases hnf
        have he := hI.pendWake k n hn (by rw [h0]; rfl) hnf0
        refine hkept _ he fun hdl => ?_
        have := hdnot _ hdl hN.light_confirmed (by rw [h0]; rfl)
        rw [hnf] at this; cases this
      | none =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hc
        have hcc := hF.confirmed_new v h0 hv
        have := hnew _ hidlt _ _ (hwaketx v hcc hidlt)
        simpa [wakeTx, wakeEvent, hid] using this
    · have he := hI.pendWake k nk hk hc hnf
      exact hkept _ he fun hdl => hne (hdl_dest _ hdl)
  ·
    intro j nj v k nk hj hl hk ha hls
    have hold : (∃ nj0, HonestNode st.nodes j nj0 ∧ nj0.light = some v) ∨
        (j = dest ∧ n.light = none ∧ nj = n') := by
      rcases back j nj hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
      · cases h0 : n.light with
        | some w =>
          rw [hF.light w h0] at hl
          left; exact ⟨n, hn, h0.trans hl⟩
        | none => right; exact ⟨rfl, rfl, rfl⟩
      · left; exact ⟨nj, hj, hl⟩
    rcases hold with ⟨nj0, hj0, hl0⟩ | ⟨rfl, h0, rfl⟩
    · rcases back k nk hk with ⟨rfl, rfl⟩ | ⟨hne, hk⟩
      · have ha0 : n.alarmed = none := by
          cases h1 : n.alarmed with
          | none => rfl
          | some w => rw [hF.alarmed w h1] at ha; cases ha
        have hls0 : ∀ l ∈ n.lights, l.1 ≠ v :=
            fun l hl => hls l (hF.lights l hl)
        have he := hI.pendLight j nj0 v k n hj0 hl0 hn ha0 hls0
        refine hkept _ he fun hdl => ?_
        have := hdlight j v hdl ha0 hls0 ((hI.nodes j nj0 hj0).light_ok v hl0)
        exact hls _ this rfl
      · have he := hI.pendLight j nj0 v k nk hj0 hl0 hk ha hls
        exact hkept _ he fun hdl => hne (hdl_dest _ hdl)
    · obtain ⟨hcc, ts, hts⟩ := hF.light_new v h0 hl
      rw [hcomb] at hts
      have hts' : ts = crypto.combined (codec.enc (.target v)) := by
        unfold Network.combine at hts
        dsimp only at hts
        split at hts
        · exact (Option.some.inj hts).symm
        · cases hts
      subst hts'
      have := hnew k (hlt k nk hk) _ _ (hlighttx v _ hcc hts k (hlt k nk hk))
      simpa [lightTx, lightEvent] using this
  ·
    intro j nj v k nk hj ha hk hd0 hfs
    have hold : (∃ nj0, HonestNode st.nodes j nj0 ∧ nj0.alarmed = some v ∧
          nj.submits = nj0.submits) ∨
        (j = dest ∧ n.alarmed = none ∧ nj.alarmed = some v ∧ nj = n') := by
      rcases back j nj hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
      · cases h0 : n.alarmed with
        | some w =>
          rw [hF.alarmed w h0] at ha
          obtain rfl := Option.some.inj ha
          left
          refine ⟨n, hn, h0, hF.submits_frozen ?_⟩
          rw [hN.alarmed_confirmed w h0]; rfl
        | none => right; exact ⟨rfl, rfl, ha, rfl⟩
      · left; exact ⟨nj, hj, ha, rfl⟩
    rcases hold with ⟨nj0, hj0, ha0, hsj⟩ | ⟨rfl, h0, ha', rfl⟩
    · rw [hsj]
      rcases back k nk hk with ⟨rfl, rfl⟩ | ⟨hne, hk⟩
      · have hd1 : n.detected = none := by
          cases h1 : n.detected with
          | none => rfl
          | some F => rw [hF.detected F h1] at hd0; cases hd0
        have hfs0 : ∀ f ∈ n.fulls, f.1 ≠ v := fun f hf => hfs f (hF.fulls f hf)
        have he := hI.pendFull j nj0 v k n hj0 ha0 hn hd1 hfs0
        refine hkept _ he fun hdl => ?_
        have hv := cert_valid (hI.nodes j nj0 hj0)
          ((hI.nodes j nj0 hj0).alarmed_confirmed v ha0)
        rw [← hsize] at hv
        have := hdfull j v _ hdl hd1 hfs0 hv
        exact hfs _ this rfl
      · have he := hI.pendFull j nj0 v k nk hj0 ha0 hk hd0 hfs
        exact hkept _ he fun hdl => hne (hdl_dest _ hdl)
    · obtain ⟨h1, h2, h3⟩ := hF.alarmed_new v h0 ha'
      have := hnew k (hlt k _ hk) _ _ (hfulltx v h1 h2 h3 k (hlt k _ hk))
      rw [hF.submits3]
      simpa [fullTx, fullEvent] using this

theorem invar_congr {Nonce : Type} {crypto : Cryptosystem Nonce}
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} {params : List (Option ACAPI.Parameters)}
    {st st' : Network.State Node} (hn : st'.nodes = st.nodes)
    (hs : st'.sched.signed = st.sched.signed)
    (hh : st'.sched.shared = st.sched.shared)
    (hp : ∀ e ∈ st.sched.pendingm, (∃ m, HonestNode st.nodes e.dest m) →
      e ∈ st'.sched.pendingm) (hI : Invar crypto addr codec params st) :
    Invar crypto addr codec params st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hI
  rw [← hn] at hp
  rw [← hn, ← hs, ← hh] at *
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_⟩
  · intro j nj v i ni hj hv hi hc hsb
    exact hp _ (h6 j nj v i ni hj hv hi hc hsb) ⟨ni, hi⟩
  · intro i ni hi hc hn'
    exact hp _ (h7 i ni hi hc hn') ⟨ni, hi⟩
  · intro j nj v i ni hj hv hi ha hl
    exact hp _ (h8 j nj v i ni hj hv hi ha hl) ⟨ni, hi⟩
  · intro j nj v k nk hj hv hk hd hf
    exact hp _ (h9 j nj v k nk hj hv hk hd hf) ⟨nk, hk⟩

theorem invar_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {codec : Codec.Bytes Message} (hinv : Codec.Invertible codec)
    (params : List (Option ACAPI.Parameters)) (st : Network.State Node)
    (tr : Network.Transition ACAPI.Context Nonce)
    (hI : Invar crypto addr codec params st) : Invar crypto addr codec params
      (Network.nextState crypto addr (handler codec) st tr) := by
  by_cases hc : ∃ dest ctx l n, tr = .local_ dest ctx l ∧
      HonestNode st.nodes dest n
  · obtain ⟨dest, ctx, l, n, rfl, hn⟩ := hc
    exact invar_local crypto hinv params st hI dest ctx l n hn
  · obtain ⟨h1, h2, h3⟩ :=
      ABCLemmas.nextState_frame crypto addr (handler codec) st
      tr (ABCLemmas.not_ok_cases st tr hc)
    refine invar_congr h1 h2 h3 ?_ hI
    rintro e he ⟨m, hm⟩
    refine ABCLemmas.pending_kept crypto addr (handler codec) st tr e he
      fun hdl => ?_
    obtain ⟨ctx, l, rfl⟩ := ABCLemmas.delivers_local hdl
    exact hc ⟨_, ctx, l, m, rfl, hm⟩

theorem initNodes_eq (params : List (Option ACAPI.Parameters)) :
    Network.initNodes ACImplementation.init params =
      params.map (Option.map ACImplementation.init) := by
  apply List.ext_getElem
  · simp [Network.initNodes]
  · intro i h1 h2
    simp only [Network.initNodes, Dafny.Seq.getElem_gen, List.getElem_map,
      Fin.getElem_fin]
    split <;> simp_all

theorem init_honest (params : List (Option ACAPI.Parameters))
    (st : Network.State Node)
    (hinit : Network.Init ACImplementation.init params st) (i : NodeID)
    (n : Node) (hn : HonestNode st.nodes i n) :
    ∃ p, HonestNode params i p ∧ n = ACImplementation.init p := by
  obtain ⟨-, hnodes⟩ := hinit
  rw [initNodes_eq] at hnodes
  rw [hnodes, honestNode_map] at hn
  obtain ⟨p, hp, rfl⟩ := hn
  exact ⟨p, hp, rfl⟩

theorem invar_init {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes Message) (params : List (Option ACAPI.Parameters))
    (hP : ACAPI.implParamsOkAt (crypto.directory addr) params)
    (st : Network.State Node)
    (hinit : Network.Init ACImplementation.init params st) :
    Invar crypto addr codec params st := by
  have hhon := init_honest params st hinit
  obtain ⟨⟨hsg, -, -⟩, hnodes⟩ := hinit
  rw [initNodes_eq] at hnodes
  have hsg' : st.sched.signed = ∅ := Finset.card_eq_zero.1 hsg
  have hinit' : ∀ i n, HonestNode st.nodes i n →
      n.submitted = none ∧ n.confirmed = none ∧ n.light = none ∧
      n.alarmed = none ∧ n.detected = none ∧ n.notified = false ∧
      n.submits = [] ∧ n.lights = [] ∧ n.fulls = [] := by
    intro i n hn
    obtain ⟨p, -, rfl⟩ := hhon i n hn
    simp [ACImplementation.init]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnodes, List.length_map]
  · intro i n hn
    obtain ⟨p, hp, rfl⟩ := hhon i n hn
    obtain ⟨hs, hid⟩ := hP.1 i p hp
    exact ⟨hP.2 i p hp, hs, hid⟩
  · intro i m n he; rw [hsg'] at he; simp at he
  · intro i n v hn hv
    rw [(hinit' i n hn).1] at hv; cases hv
  · intro i n hn
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hinit' i n hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all
  · intro j nj v i ni hj hv
    rw [(hinit' j nj hj).1] at hv; cases hv
  · intro i ni hi hc
    rw [(hinit' i ni hi).2.1] at hc; cases hc
  · intro j nj v i ni hj hv
    rw [(hinit' j nj hj).2.2.1] at hv; cases hv
  · intro j nj v k nk hj hv
    rw [(hinit' j nj hj).2.2.2.1] at hv; cases hv

end Async.ACRemoveNetwork
