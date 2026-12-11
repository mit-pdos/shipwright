import ABC.AC.Leaf.Step
import ABC.Lemmas
import Async.Link.AbstractProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)
open Classical

namespace Async.ACRemoveNetwork

section Congr

variable (codec : Codec.Bytes Message)

theorem keepSubmit_congr (N : Node) (rt rt' : PInput) (esigs : List ByteArray)
    (j : NodeID) (v : ByteArray)
    (hv : ∀ j m s, rt.sys.verify j (codec.enc m) s () =
      rt'.sys.verify j (codec.enc m) s ())
    (hs : ∀ j m s, rt.sys.threshold.verifyShare j (codec.enc m) s () =
      rt'.sys.threshold.verifyShare j (codec.enc m) s ()) :
    ACImplementation.keepSubmit codec N rt esigs j v =
      ACImplementation.keepSubmit codec N rt' esigs j v := by
  unfold ACImplementation.keepSubmit ACImplementation.submitValid
  rcases esigs with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp only [hv, hs]

theorem keepLight_congr (N : Node) (rt rt' : PInput) (v ts : ByteArray)
    (ht : ∀ m s, rt.sys.threshold.verifyThreshold (codec.enc m) s () =
      rt'.sys.threshold.verifyThreshold (codec.enc m) s ()) :
    ACImplementation.keepLight codec N rt v ts =
      ACImplementation.keepLight codec N rt' v ts := by
  unfold ACImplementation.keepLight
  simp only [ht]

theorem keepFull_congr (N : Node) (rt rt' : PInput) (v : ByteArray)
    (c : List (NodeID × ByteArray))
    (hv : ∀ j m s, rt.sys.verify j (codec.enc m) s () =
      rt'.sys.verify j (codec.enc m) s ()) :
    ACImplementation.keepFull codec N rt v c =
      ACImplementation.keepFull codec N rt' v c := by
  unfold ACImplementation.keepFull ACImplementation.fullValid
  simp only [hv]

theorem msgNode_congr (pre node : Node) (rt rt' : PInput)
    (hevt : rt.evt = rt'.evt)
    (hv : ∀ j m s, rt.sys.verify j (codec.enc m) s () =
      rt'.sys.verify j (codec.enc m) s ())
    (hs : ∀ j m s, rt.sys.threshold.verifyShare j (codec.enc m) s () =
      rt'.sys.threshold.verifyShare j (codec.enc m) s ())
    (ht : ∀ m s, rt.sys.threshold.verifyThreshold (codec.enc m) s () =
      rt'.sys.threshold.verifyThreshold (codec.enc m) s ()) :
    msgNode codec pre node rt = msgNode codec pre node rt' := by
  unfold msgNode
  rw [hevt]
  split
  · unfold ACImplementation.handleMessage
    repeat' split
    all_goals first
      | exact keepSubmit_congr codec _ _ _ _ _ _ hv hs
      | exact keepLight_congr codec _ _ _ _ _ ht
      | exact keepFull_congr codec _ _ _ _ _ hv
      | rfl
  · rfl

theorem confNode_congr (node : Node) (rt rt' : PInput)
    (hc : ∀ m sh, rt.sys.threshold.combine (codec.enc m) sh =
      rt'.sys.threshold.combine (codec.enc m) sh) :
    confNode codec node rt = confNode codec node rt' := by
  unfold confNode
  simp only [hc]

theorem confBuf_congr (node : Node) (rt rt' : PInput)
    (hc : ∀ m sh, rt.sys.threshold.combine (codec.enc m) sh =
      rt'.sys.threshold.combine (codec.enc m) sh) :
    confBuf codec node rt = confBuf codec node rt' := by
  unfold confBuf
  simp only [hc]

theorem handler_congr (n : Node) (i i' : AInput) (henv : i.env = i'.env)
    (hctx : i.ctx = i'.ctx) (hevt : i.evt = i'.evt)
    (htr : i.sys.transmit = Network.transmit)
    (htr' : i'.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign) (hsign' : i'.sys.sign = Network.sign)
    (hshare : i.sys.threshold.signShare = Network.signShare)
    (hshare' : i'.sys.threshold.signShare = Network.signShare)
    (hv : ∀ j m s, (ninp n i).sys.verify j (codec.enc m) s () =
      (ninp n i').sys.verify j (codec.enc m) s ())
    (hs : ∀ j m s, (ninp n i).sys.threshold.verifyShare j (codec.enc m) s () =
      (ninp n i').sys.threshold.verifyShare j (codec.enc m) s ())
    (ht : ∀ m s, (ninp n i).sys.threshold.verifyThreshold (codec.enc m) s () =
      (ninp n i').sys.threshold.verifyThreshold (codec.enc m) s ())
    (hc : ∀ m sh, (ninp n i).sys.threshold.combine (codec.enc m) sh =
      (ninp n i').sys.threshold.combine (codec.enc m) sh) :
    handler codec n i = handler codec n i' := by
  have h2 : node2 codec n i = node2 codec n i' := by
    unfold node2 node1
    rw [hctx]
    exact msgNode_congr codec _ _ _ _
      (by simp [ninp, Async.Runtime.Input.atNodes, hevt]) hv hs ht
  have h3 : node3 codec n i = node3 codec n i' := by
    unfold node3
    rw [h2]
    exact confNode_congr codec _ (ninp n i) (ninp n i') (fun m sh => hc m sh)
  apply Prod.ext
  · rw [handler_fst, handler_fst]
    unfold node4
    rw [h3]
  · rw [handler_snd codec n i htr hsign hshare,
      handler_snd codec n i' htr' hsign' hshare', henv, hctx, h2, h3,
      confBuf_congr codec _ (ninp n i) (ninp n i') (fun m sh => hc m sh)]

end Congr

theorem handler_env (codec : Codec.Bytes Message) (n : Node) (i : AInput)
    (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign)
    (hshare : i.sys.threshold.signShare = Network.signShare) :
    handler codec n i = ((handler codec n { i with env := ∅ }).1,
      i.env ∪ (handler codec n { i with env := ∅ }).2) := by
  have h := handler_congr codec n i { i with env := ∅ }
  apply Prod.ext
  · rw [handler_fst, handler_fst]
    rfl
  · rw [handler_snd codec n i htr hsign hshare,
      handler_snd codec n { i with env := ∅ } htr hsign hshare]
    simp only [Finset.empty_union]
    rfl

theorem step_validEncoding (codec : Codec.Bytes Message) (n : Node)
    (i : AInput) (htr : i.sys.transmit = Network.transmit)
    (hsign : i.sys.sign = Network.sign)
    (hshare : i.sys.threshold.signShare = Network.signShare)
    (henv : i.env = ∅) : ProofBuilder.TransmissionEncodingValidBuffer codec
      (handler codec n i).2 := by
  rw [handler_snd codec n i htr hsign hshare, henv]
  intro tx htx
  simp only [Finset.empty_union, Finset.mem_union] at htx
  have hnil : ∀ m, tx.msg = codec.enc m → tx.sigs = [] →
      ProofBuilder.ValidEncoding codec tx.msg ∧
      ∀ k (h : k < tx.sigs.length),
        ProofBuilder.ValidEncoding codec tx.sigs[k].msg := by
    intro m hm hs
    refine ⟨⟨m, hm.symm⟩, fun k hk => ?_⟩
    simp [hs] at hk
  rcases htx with (h | h) | h
  · unfold subBuf at h
    split at h
    · simp only [Finset.mem_image, Finset.mem_range] at h
      obtain ⟨d, -, rfl⟩ := h
      refine ⟨⟨_, rfl⟩, fun k hk => ?_⟩
      simp only [subTx, List.length_cons, List.length_nil] at hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · simp at h
  · unfold confBuf at h
    split at h
    · split_ifs at h
      · simp only [Finset.mem_union, ABCLemmas.mem_sendTo] at h
        rcases h with h | ⟨-, rfl⟩
        · split at h
          · simp only [Finset.mem_image] at h
            obtain ⟨d, -, rfl⟩ := h
            exact hnil _ rfl rfl
          · simp at h
        · exact hnil _ rfl rfl
      · simp at h
    · simp at h
  · unfold alarmBuf at h
    split at h
    · split_ifs at h
      · simp only [Finset.mem_image] at h
        obtain ⟨d, -, rfl⟩ := h
        exact hnil _ rfl rfl
      · simp at h
    · simp at h

noncomputable def sysv {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (honest : List Bool)
    (signed shared : Finset Envelope) : Network.API Nonce :=
  { Network.procedures crypto honest signed shared with
    verify := Network.verifyKey crypto honest
      (ProofBuilder.signedFilter codec signed),
    threshold := (Network.procedures crypto honest signed
      (ProofBuilder.signedFilter codec shared)).threshold }

theorem handler_filter {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (hinv : Codec.Invertible codec) (n : Node)
    (i : AInput) (honest : List Bool) (signed shared : Finset Envelope) :
    handler codec n
        { i with sys := Network.procedures crypto honest signed shared } =
      handler codec n
        { i with sys := sysv crypto codec honest signed shared } := by
  have hd : ∀ m : Message, (codec.dec (codec.enc m)).isSome = true :=
    fun m => by rw [ABCLemmas.dec_enc hinv]; rfl
  refine handler_congr codec n _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
    ?_
  · intro j m s
    simp only [ninp, Async.Runtime.Input.atNodes,
      Async.Runtime.Procedures.atNodes_verify, sysv, Network.procedures,
      ABCLemmas.verifier_verifyKey_signedFilter codec crypto honest signed _ j
        _ (hd m)]
  · intro j m s
    simp only [ninp, Async.Runtime.Input.atNodes,
      Async.Runtime.Procedures.atNodes_threshold,
      Async.Runtime.Threshold.atNodes_verifyShare, sysv, Network.procedures,
      ABCLemmas.verifier_verifyShareKey_signedFilter codec crypto honest shared
        _ j _ (hd m)]
  · intro m s
    simp only [ninp, Async.Runtime.Input.atNodes,
      Async.Runtime.Procedures.atNodes_threshold,
      Async.Runtime.Threshold.atNodes_verifyThreshold, sysv,
      Network.procedures,
      ABCLemmas.verifyThreshold_signedFilter codec crypto honest
        shared _ (hd m)]
  · intro m sh
    simp only [ninp, Async.Runtime.Input.atNodes,
      Async.Runtime.Procedures.atNodes_threshold,
      Async.Runtime.Threshold.atNodes_combine, sysv, Network.procedures,
      ABCLemmas.combiner_combineKey_signedFilter codec crypto honest shared _
        _ (hd m)]

theorem query_filter {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (hinv : Codec.Invertible codec) (n : Node)
    (honest : List Bool) (signed : Finset Envelope)
    (c c' : Async.ProgramQuery.Cryptography LazySignature) (evt : Event)
    (hc : c.verify = Network.verifyKey crypto honest signed)
    (hc' : c'.verify = Network.verifyKey crypto honest
      (ProofBuilder.signedFilter codec signed)) :
    ACImplementation.interface codec n { sys := c, evt := evt } =
      ACImplementation.interface codec n { sys := c', evt := evt } := by
  have hd : ∀ m : Message, (codec.dec (codec.enc m)).isSome = true :=
    fun m => by rw [ABCLemmas.dec_enc hinv]; rfl
  simp only [ACImplementation.interface, ACImplementation.interfaceHelper,
    Async.ProgramQuery.Input.atNodes, Async.ProgramQuery.Cryptography.atNodes,
    hc, hc', ACAPI.Query.mk.injEq, true_and]
  funext j pf
  unfold ACImplementation.checkCulprit
  split
  · simp only [ABCLemmas.verifier_verifyKey_signedFilter codec crypto honest
      signed _ j _ (hd _)]
  · rfl

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (hinv : Codec.Invertible codec) :
    ProofBuilder.ProgramHandleValid
      (ProofBuilder.networkProgram ACImplementation.leaf)
      ACImplementation.interface crypto codec Eq Eq := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed shared
  refine ⟨?_, ?_, ?_, nofun, ?_⟩
  · exact handler_env codec node
      { inputb with sys := Network.procedures crypto honest signed shared } rfl
      rfl rfl
  · exact step_validEncoding codec node
      { inputb with sys := Network.procedures crypto honest signed shared,
                    env := ∅ } rfl rfl rfl rfl
  · exact handler_filter crypto codec hinv node inputb honest signed shared
  · exact query_filter crypto codec hinv node honest signed _ _ _ rfl rfl

end Async.ACRemoveNetwork
