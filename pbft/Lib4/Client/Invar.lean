import Framework.Link.Reduction
import Framework.Link.AbstractProof
import Framework.Pbftaux.Spec.LibraryFacts
import Framework.Pbftaux.Spec.SpecLibrary
import Lib4.Client.ClientRemoveNetwork
import Framework.Netaux.NetworkSimplificationProof

open Runtime (NodeID Time Event Signature)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace ClientRemoveNetwork

theorem verify_signedFilter {Nonce M : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope)
    (src : NodeID) (msg : EnumeratedNetwork.Message) (sig : EnumeratedNetwork.Signature)
    (h : (codec.dec msg).isSome = true) :
    EnumeratedNetwork.verify crypto honest (ProofBuilder.signedFilter codec signed) src
      msg sig = EnumeratedNetwork.verify crypto honest signed src msg sig := by
  have hm :
      EnumeratedNetwork.Envelope.mk src msg ∈ ProofBuilder.signedFilter codec signed ↔
      EnumeratedNetwork.Envelope.mk src msg ∈ signed := by
    simp only [ProofBuilder.signedFilter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨he, -⟩, hee⟩
      cases e; cases hee; exact he
    · intro he; exact ⟨_, ⟨he, h⟩, rfl⟩
  ext u
  simp only [EnumeratedNetwork.verify, hm]

theorem verifier_signedFilter {Nonce M : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (d : Runtime.Directory.Indexed)
    (src : NodeID) (msg : EnumeratedNetwork.Message) (sig : EnumeratedNetwork.Signature)
    (h : (codec.dec msg).isSome = true) :
    d.verifier (EnumeratedNetwork.verifyKey crypto honest
        (ProofBuilder.signedFilter codec signed)) src msg sig =
      d.verifier (EnumeratedNetwork.verifyKey crypto honest signed) src msg sig := by
  ext u
  cases u
  exact EnumeratedNetwork.atNodes_verify_congr crypto honest _ _ d src msg sig
    (fun s => by
      rw [verify_signedFilter crypto codec honest signed s msg sig h])

private theorem programHandleValid_env {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (d : Runtime.Directory.Indexed)
    (node : ClientImplementation.Node)
    (env : Buffer) (ctx0 : ClientAPI.Context) (evt : Event) :
    ClientImplementation.handleHelper codec node
      { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes d,
        env := env, ctx := ctx0, evt := evt } =
    ((ClientImplementation.handleHelper codec node
          { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes d,
            env := ∅, ctx := ctx0, evt := evt }).1,
      env ∪ (ClientImplementation.handleHelper codec node
            { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes d,
              env := ∅, ctx := ctx0, evt := evt }).2) := by
  simp only [ClientImplementation.handleHelper]
  cases evt with
  | interrupt =>
    simp only
    generalize ctx0.interrupt () = c
    cases c with
    | sendRequest val =>
      simp only; split_ifs <;>
        simp [EnumeratedNetwork.procedures, EnumeratedNetwork.transmitter_union d env]
    | sendResponse oval =>
      simp only; split_ifs <;>
        simp [EnumeratedNetwork.procedures, EnumeratedNetwork.transmitter_union d env]
    | noop => simp
  | timeout etime =>
    simp only
    split_ifs <;> simp [EnumeratedNetwork.procedures,
      LibraryFacts.transmitAll_transmitter_union d env]
  | message emsg esigs =>
    simp only
    rcases hd : codec.dec emsg with _ | ⟨val⟩ | ⟨src, raw⟩ | ⟨oval⟩
    · simp
    · simp only [ClientImplementation.issueEchoMessage]
      cases node.sendrespval <;> split_ifs <;>
          simp [EnumeratedNetwork.procedures, EnumeratedNetwork.transmitter_union d env]
    · dsimp only
      rcases hr : codec.dec raw with _ | ⟨val⟩ | ⟨src', raw'⟩ | ⟨oval⟩ <;> dsimp only <;>
        simp only [Prod.ext_iff, apply_ite Prod.fst, apply_ite Prod.snd,
                                                                 ite_self,
          Finset.union_empty, and_self]
    · dsimp only
      simp only [Finset.union_empty]

private theorem transmitter_valid
    (codec : Codec.Bytes ClientImplementation.Message)
    (d : Runtime.Directory.Indexed)
    (i : NodeID) (msg : EnumeratedNetwork.Message) (sigs : List EnumeratedNetwork.Message)
    (hm : ProofBuilder.ValidEncoding codec msg)
    (hs : ∀ s ∈ sigs, ProofBuilder.ValidEncoding codec s) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (d.transmitter EnumeratedNetwork.transmit ∅ i msg sigs) := by
  intro tx htx
  obtain ⟨hm', hs'⟩ := EnumeratedNetwork.transmitter_mem d _ _ _ tx htx
  refine ⟨hm' ▸ hm, fun j hj => ?_⟩
  subst hs'
  exact hs _ (List.getElem_mem hj)

local macro "enc_tac" : tactic => `(tactic| (
  simp only [Runtime.Procedures.atNodes_transmit,
    Runtime.Procedures.atNodes_sign, EnumeratedNetwork.procedures]
  first
  | exact transmitter_valid _ _ _ _ _ ⟨_, rfl⟩
      (by simp [EnumeratedNetwork.sign, ProofBuilder.ValidEncoding])
  | simp [ProofBuilder.TransmissionEncodingValidBuffer]))

private theorem programHandleValid_enc {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (d : Runtime.Directory.Indexed)
    (node : ClientImplementation.Node)
    (env : Buffer) (ctx0 : ClientAPI.Context) (evt : Event) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (ClientImplementation.handleHelper codec node
        { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes d,
          env := ∅, ctx := ctx0, evt := evt }).2 := by
  simp only [ClientImplementation.handleHelper]
  cases evt with
  | interrupt =>
    simp only
    generalize ctx0.interrupt () = c
    cases c with
    | sendRequest val => simp only; split_ifs <;> enc_tac
    | sendResponse oval => simp only; split_ifs <;> enc_tac
    | noop => simp [ProofBuilder.TransmissionEncodingValidBuffer]
  | timeout etime =>
    simp only
    split_ifs <;> simp only [Runtime.Procedures.atNodes_transmit,
      Runtime.Procedures.atNodes_sign, EnumeratedNetwork.procedures] <;>
    first
    | intro tx htx
      obtain ⟨hm, hs⟩ := LibraryFacts.transmitAll_transmitter_mem d _ _
        _ tx htx
      refine ⟨⟨_, hm.symm⟩, fun j hj => ?_⟩
      simp only [hs, List.length_singleton] at hj
      simp only [hs, List.getElem_singleton, EnumeratedNetwork.sign]
      exact ⟨_, rfl⟩
    | simp [ProofBuilder.TransmissionEncodingValidBuffer]
  | message emsg esigs =>
    simp only
    rcases hd : codec.dec emsg with _ | ⟨val⟩ | ⟨src, raw⟩ | ⟨oval⟩
    · simp [ProofBuilder.TransmissionEncodingValidBuffer]
    · simp only [ClientImplementation.issueEchoMessage]
      cases node.sendrespval <;> split_ifs <;> enc_tac
    · dsimp only
      rcases hr : codec.dec raw with _ | ⟨val⟩ | ⟨src', raw'⟩ | ⟨oval⟩ <;> dsimp only <;>
        simp only [apply_ite Prod.snd, ite_self,
                                                                 ProofBuilder.TransmissionEncodingValidBuffer,
          Finset.notMem_empty, false_imp_iff, implies_true]
    · dsimp only
      simp [ProofBuilder.TransmissionEncodingValidBuffer]

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message) :
    ProofBuilder.ProgramHandleValid ClientImplementation.program
      ClientImplementation.interface
      crypto codec Eq AbstractClient.QueryEquivalence := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed time
  rcases inputb with ⟨sys, env, ctx0, evt⟩
  simp only [ProofBuilder.ProgramHandleValidAt, ProgramCodec.program,
    ClientImplementation.program, ClientImplementation.handle,
    Runtime.Input.atNodes]
  refine ⟨?_, ?_, ?_, nofun, ?_⟩
  · exact programHandleValid_env crypto codec honest signed time
        node.params.dir node env ctx0 evt
  · exact programHandleValid_enc crypto codec honest signed time
        node.params.dir node env ctx0 evt
  · simp only [ClientImplementation.handleHelper]
    cases evt with
    | interrupt => rfl
    | timeout etime => rfl
    | message emsg esigs =>
      dsimp only
      rcases hd : codec.dec emsg with _ | ⟨val⟩ | ⟨src, raw⟩ | ⟨oval⟩
      · rfl
      · dsimp only
        simp only [EnumeratedNetwork.procedures, Runtime.Procedures.atNodes_verify,
          verifier_signedFilter crypto codec honest signed _ _ emsg _
            (by simp [hd])]
        rfl
      · dsimp only
        rcases hr :
            codec.dec raw with _ | ⟨val⟩ | ⟨src', raw'⟩ | ⟨oval⟩ <;> dsimp only
        simp only [EnumeratedNetwork.procedures, Runtime.Procedures.atNodes_verify,
          verifier_signedFilter crypto codec honest signed _ _ raw _
            (by simp [hr])]
        rfl
      · rfl
  · simp only [AbstractClient.QueryEquivalence, ClientImplementation.interface,
      ClientImplementation.interfaceHelper,
        AbstractClient.CheckReceivedMessageEquivalence,
      ClientImplementation.checkSendableMessage,
        ClientImplementation.checkSendableMessageHelper,
      ClientImplementation.checkTermination,
        ClientImplementation.checkReceivedMessage,
      ClientImplementation.doCheckReceivedMessage,
        ClientImplementation.doCheckSendableMessage,
      ClientImplementation.outstandingRequest, ProgramQuery.Input.atNodes,
      ProgramQuery.Cryptography.atNodes]
    refine ⟨?_, ?_, ?_, trivial⟩
    · cases evt with
      | message emsg esigs =>
        simp only
        split
        · rcases hd :
              codec.dec emsg with _ | ⟨val⟩ | ⟨src, raw⟩ | ⟨oval⟩ <;> simp only
          simp only [EnumeratedNetwork.procedures,
            verifier_signedFilter crypto codec honest signed _ _ emsg _
              (by simp [hd])]
          rfl
        · rfl
      | _ => rfl
    · cases evt with
      | message emsg esigs =>
        simp only
        split
        · rcases hd :
              codec.dec emsg with _ | ⟨val⟩ | ⟨src, raw⟩ | ⟨oval⟩ <;> simp only
          rcases hr :
              codec.dec raw with _ | ⟨val⟩ | ⟨src', raw'⟩ | ⟨oval⟩ <;> simp only
          simp only [EnumeratedNetwork.procedures,
            verifier_signedFilter crypto codec honest signed _ _ raw _
              (by simp [hr])]
          rfl
        · rfl
      | _ => rfl
    · intro proof
      rcases RuntimeLibrary.unpackPair proof with _ | ⟨m1, m2⟩
      · rfl
      · simp only
        rcases hd :
            codec.dec m1 with _ | ⟨val⟩ | ⟨src, raw⟩ | ⟨oval⟩ <;> simp only
        simp only [EnumeratedNetwork.procedures,
          verifier_signedFilter crypto codec honest signed _ _ m1 _
            (by simp [hd])]
        rfl

theorem nextState_local {Node Context Nonce : Type} [Inhabited Node]
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (dest : Nat) (ctx : Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)) :
    EnumeratedNetwork.nextState crypto addr handle st (.local_ dest ctx l) =
      let input : Runtime.Input Buffer Context LazySignature :=
        { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
            st.sched.signed
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
          env := ∅, ctx := ctx, evt :=
            EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }
      let r := handle st.nodes[dest]!.get! input
      { sched := EnumeratedNetwork.schedTransmit crypto
          addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l)) r.2 dest,
        nodes := st.nodes.set dest (some r.1) } := by
  have hok' := hok
  simp only [EnumeratedNetwork.TransitionOk] at hok'
  have hg : st.nodes[dest]!.get hok'.2.1 = st.nodes[dest]!.get! := by
    rw [Option.get_eq_get!]
  unfold EnumeratedNetwork.nextState
  simp only [hok, not_true_eq_false, ↓reduceDIte]
  simp only [hg]

theorem nextState_other {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Context Nonce)
    (h : ¬ ∃ dest ctx l, tr = .local_ dest ctx l ∧ EnumeratedNetwork.TransitionOk st tr) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).nodes = st.nodes ∧
    (EnumeratedNetwork.nextState crypto addr handle st tr).sched.signed = st.sched.signed ∧
    (EnumeratedNetwork.nextState crypto addr handle st tr).sched.pendingm ⊆
      st.sched.pendingm := by
  unfold EnumeratedNetwork.nextState
  split
  · split
    · refine ⟨rfl, ?_, (NetworkSimplification.schedHandle_facts _ _).2.2.1⟩
      simp [EnumeratedNetwork.schedHandle]
    · refine ⟨rfl, ?_, (NetworkSimplification.schedHandle_facts _ _).2.2.1⟩
      simp only [EnumeratedNetwork.schedHandle]; split_ifs <;> rfl
    · exact ⟨rfl, rfl, le_refl _⟩
  · split
    next g _ _ => cases g <;> exact ⟨rfl, rfl, le_refl _⟩
    next dest ctx l hok1 _ => exact absurd ⟨dest, ctx, l, rfl, hok1⟩ h

def NodeNamed {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (honest : List Bool)
    (node : ClientImplementation.Node) : Prop :=
  node.params.dir.dir = (crypto.directory addr) ∧ node.params.size = honest.length ∧
  node.params.priv.leader0 < node.params.size ∧
  node.params.client < node.params.size

theorem NodeNamed.procedures {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {honest : List Bool} {node : ClientImplementation.Node}
    (h : NodeNamed crypto addr honest node) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) :
    (EnumeratedNetwork.procedures crypto honest signed time).atNodes node.params.dir =
      EnumeratedNetwork.nodeProcedures crypto node.params.dir honest signed time :=
  EnumeratedNetwork.procedures_atNodes crypto honest signed time _ h.1.symm h.2.1

theorem NodeInvar.named {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes ClientImplementation.Message}
    {st : ClientNetwork.State} {node : ClientImplementation.Node} {id : Nat}
    (h : NodeInvar crypto addr codec st node id) :
    NodeNamed crypto addr (EnumeratedNetwork.honestNodes st.nodes) node :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by simp only [EnumeratedNetwork.honestNodes, List.length_map]; exact h.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem handleHelper_cases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (node : ClientImplementation.Node) (ctx : ClientAPI.Context) (evt : Event)
    (hp : NodeNamed crypto addr honest node) :
    let r := ClientImplementation.handleHelper codec node
      { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes
          node.params.dir, env := ∅, ctx := ctx, evt := evt }
    (∃ view, r = ({ node with view := view }, ∅) ∧
      ∀ etime, evt = .timeout etime → node.sendreqval.isSome = false) ∨
    (∃ view val, evt = .interrupt ∧ ctx.interrupt () = .sendRequest val ∧
      node.params.id = node.params.client ∧ node.sendreqval = none ∧
      let t := if time > node.time then time else node.time
      let msg := codec.enc (.request val)
      r =
        ({ node with view := view, sendreqval := some val, sent :=
                      t, time := t },
        {⟨node.params.dir.address! (ProtocolDefinitions.leader
            node.params.priv.leader0 node.params.size view), msg, [msg]⟩})) ∨
    (∃ view oval, evt = .interrupt ∧ ctx.interrupt () = .sendResponse oval ∧
      node.sendrespval = none ∧
      let raw := codec.enc (.rawResponse oval)
      r = ({ node with view := view, sendrespval := some oval },
        {⟨node.params.dir.address! node.params.client,
            codec.enc (.response node.params.id raw), [raw]⟩})) ∨
    (∃ etime, evt = .timeout etime ∧ node.sendreqval.isSome = true ∧
      let t := if etime > node.time then etime else node.time
      let msg := codec.enc (.request node.sendreqval.get!)
      node.sent + node.params.duration < t ∧ node.cert = none ∧
      r = ({ node with time := t, sent := t },
        Dafny.Set.ofFn node.params.size
          (fun i => ⟨node.params.dir.address! i, msg, [msg]⟩))) ∨
    (∃ etime, evt = .timeout etime ∧ node.sendreqval.isSome = true ∧
      let t := if etime > node.time then etime else node.time
      ¬ (node.sent + node.params.duration < t ∧ node.cert = none) ∧
      r = ({ node with time := t }, ∅)) ∨
    (∃ emsg esigs val, evt = .message emsg esigs ∧ codec.dec emsg =
      some (.request val) ∧ esigs.length = 1 ∧
      EnumeratedNetwork.verify crypto honest signed node.params.client emsg esigs[0]! () =
        true ∧
      r = ({ node with recvreq := if node.recvreq.isSome then node.recvreq
                                  else some (val,
                                                               RuntimeLibrary.packPair emsg esigs[0]!) },
        match node.sendrespval with
        | some v =>
          {⟨node.params.dir.address! node.params.client,
            codec.enc (.response node.params.id (codec.enc (.rawResponse v))),
            [codec.enc (.rawResponse v)]⟩}
        | none => ∅)) ∨
    (∃ emsg esigs src raw ov, evt = .message emsg esigs ∧
      codec.dec emsg = some (.response src raw) ∧
        codec.dec raw = some (.rawResponse ov) ∧
      node.params.id = node.params.client ∧ src ∉ node.recvresp ∧
        src < node.params.size ∧
      esigs.length = 1 ∧
        EnumeratedNetwork.verify crypto honest signed src raw esigs[0]! () = true ∧
      let vlist' :=
        (if h : raw ∈ node.voters then node.voters.get raw h else []) ++
        [(src, esigs[0]!)]
      r = ({ node with recvresp := node.recvresp.insert src (raw, esigs[0]!),
                       voters := node.voters.insert raw vlist',
                       cert :=
                         if Quorum.superminority node.params.size
                         vlist'.length &&
                                   node.cert.isNone then
                                     some ⟨ov, vlist'⟩ else node.cert },
        ∅)) := by
  intro r
  have hr : r = ClientImplementation.handleHelper codec node
      { sys := EnumeratedNetwork.nodeProcedures crypto node.params.dir honest signed time,
        env := ∅,
        ctx := ctx, evt := evt } := by
    rw [← hp.procedures]
  clear_value r
  obtain ⟨-, hsz, hl0, hcl⟩ := hp
  have hcl' : node.params.client < honest.length := hsz ▸ hcl
  rw [ClientImplementation.handleHelper] at hr
  cases evt with
  | interrupt =>
    simp only at hr
    generalize hc : ctx.interrupt () = c at hr
    cases c with
    | sendRequest val =>
      by_cases h : node.params.id = node.params.client ∧ node.sendreqval = none
      · simp only [h, Option.isNone_none, decide_true, Bool.and_self,
            ↓reduceIte] at hr
        right; left
        refine ⟨if ctx.nowCommitView node.view = true then node.view + 1 else node.view,
          val, rfl, rfl, h.1, h.2, ?_⟩
        have hlt : _ < node.params.dir.size := ProtocolDefinitions.leader_lt
          node.params.priv.leader0 node.params.size (if ctx.nowCommitView
            node.view = true then node.view + 1 else node.view) hl0
        rw [hr]
        simp only [EnumeratedNetwork.nodeProcedures, EnumeratedNetwork.nodeTransmit, hlt,
          ↓reduceIte]
        simp [EnumeratedNetwork.transmit, EnumeratedNetwork.sign, EnumeratedNetwork.clock]
      · have h' : ¬ (decide (node.params.id = node.params.client) &&
            node.sendreqval.isNone) = true := by
          simpa [Option.isNone_iff_eq_none] using h
        simp only [h'] at hr
        left; exact ⟨_, hr, fun _ h => nomatch h⟩
    | sendResponse oval =>
      by_cases h : node.sendrespval = none
      · simp only [h, Option.isNone_none, ↓reduceIte] at hr
        right; right; left
        refine ⟨if ctx.nowCommitView node.view = true then node.view + 1 else node.view,
          oval, rfl, rfl, h, ?_⟩
        rw [hr]
        simp only [EnumeratedNetwork.nodeProcedures, EnumeratedNetwork.nodeTransmit,
          show node.params.client < node.params.dir.size from hcl, ↓reduceIte]
        simp [EnumeratedNetwork.transmit, EnumeratedNetwork.sign]
      · have h' : ¬ node.sendrespval.isNone =
            true := by simpa [Option.isNone_iff_eq_none] using h
        simp only [h'] at hr
        left; exact ⟨_, hr, fun _ h => nomatch h⟩
    | noop => left; exact ⟨_, hr, fun _ h => nomatch h⟩
  | timeout etime =>
    simp only at hr
    by_cases h1 : node.sendreqval.isSome = true
    · by_cases h2 : node.sent + node.params.duration <
          (if etime > node.time then etime else node.time) ∧ node.cert = none
      · simp only [h1, h2, decide_true, Option.isNone_none, Bool.and_self,
            ↓reduceIte] at hr
        right; right; right; left
        refine ⟨etime, rfl, h1, h2.1, h2.2, ?_⟩
        rw [hr]
        simp only [EnumeratedNetwork.nodeProcedures]
        rw [LibraryFacts.transmitAll_node _ _ _ _ _ le_rfl]
        simp [EnumeratedNetwork.sign, h2.2]
      · have h' : ¬ (true && decide (node.sent + node.params.duration <
            (if etime > node.time then etime else node.time)) &&
              node.cert.isNone) = true := by
          simpa [Option.isNone_iff_eq_none] using h2
        simp only [h1, ↓reduceIte] at hr
        simp only [h'] at hr
        right; right; right; right; left
        exact ⟨etime, rfl, h1, h2, hr⟩
    · simp only [h1, ↓reduceIte, Bool.false_eq_true] at hr
      left; exact ⟨node.view, hr, fun _ _ => by simpa using h1⟩
  | message emsg esigs =>
    simp only at hr
    rcases hd : codec.dec emsg with _ | ⟨val⟩ | ⟨src, raw⟩ | ⟨oval⟩ <;> rw [hd] at hr <;>
      dsimp only at hr
    · left; exact ⟨node.view, hr, fun _ h => nomatch h⟩
    · by_cases h1 : esigs.length ≠ 1
      · simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte] at hr
        left; exact ⟨node.view, hr, fun _ h => nomatch h⟩
      · simp only [h1, ↓reduceIte] at hr
        by_cases h2 :
            EnumeratedNetwork.verify crypto honest signed node.params.client emsg
            esigs[0]! () = true
        · simp only [EnumeratedNetwork.nodeProcedures,
              EnumeratedNetwork.nodeVerify_of_lt crypto honest signed hcl', h2,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
          right; right; right; right; right; left
          refine ⟨emsg, esigs, val, rfl, hd, by simpa using h1, h2, ?_⟩
          rw [hr]
          simp only [ClientImplementation.issueEchoMessage]
          cases node.sendrespval <;>
            simp [EnumeratedNetwork.nodeTransmit,
              show node.params.client < node.params.dir.size from hcl,
              EnumeratedNetwork.transmit, EnumeratedNetwork.sign]
        · simp only [EnumeratedNetwork.nodeProcedures,
            EnumeratedNetwork.nodeVerify_of_lt crypto honest signed hcl', h2,
            Bool.not_false, ↓reduceIte] at hr
          left; exact ⟨node.view, hr, fun _ h => nomatch h⟩
    · rcases hr' : codec.dec raw with _ | ⟨val⟩ | ⟨src', raw'⟩ | ⟨ov⟩ <;> rw [hr'] at hr <;>
        dsimp only at hr
      iterate 3
          (simp only [ite_self]
          at hr; left; exact ⟨node.view, hr, fun _ h => nomatch h⟩)
      by_cases h1 : node.params.id = node.params.client
      · by_cases h2 : src ∈ node.recvresp
        · simp only [h1, h2, ↓reduceIte] at hr
          left; exact ⟨node.view, hr, fun _ h => nomatch h⟩
        · by_cases h3 : src ≥ node.params.size
          · simp only [h1, h2, h3, ↓reduceIte] at hr
            left; exact ⟨node.view, hr, fun _ h => nomatch h⟩
          · have hs' : src < honest.length := hsz ▸ Nat.lt_of_not_ge h3
            by_cases h4 : esigs.length ≠ 1
            · simp only [h1, h2, h3, ne_eq, h4, not_false_eq_true, ↓reduceIte]
                  at hr
              left; exact ⟨node.view, hr, fun _ h => nomatch h⟩
            · by_cases h5 :
                  EnumeratedNetwork.verify crypto honest signed src raw esigs[0]! () =
                  true
              · simp only [h1, h2, h3, h4, EnumeratedNetwork.nodeProcedures,
                  EnumeratedNetwork.nodeVerify_of_lt crypto honest signed hs', h5,
                  ↓reduceIte] at hr
                right; right; right; right; right; right
                exact ⟨emsg, esigs, src, raw, ov, rfl, hd, hr', h1, h2,
                  Nat.lt_of_not_ge h3, by simpa using h4, h5, hr⟩
              · simp only [h1, h2, h3, h4, EnumeratedNetwork.nodeProcedures,
                  EnumeratedNetwork.nodeVerify_of_lt crypto honest signed hs', h5,
                  ↓reduceIte] at hr
                left; exact ⟨node.view, hr, fun _ h => nomatch h⟩
      · simp only [h1, ↓reduceIte] at hr
        left; exact ⟨node.view, hr, fun _ h => nomatch h⟩
    · left; exact ⟨node.view, hr, fun _ h => nomatch h⟩

theorem schedTransmit_eq {Nonce : Type}
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (sched : EnumeratedNetwork.Schedule)
    (transmits : Finset EnumeratedNetwork.Transmission) (src : Nat) :
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).stable = sched.stable ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).delay = sched.delay ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).time = sched.time ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).donet = sched.donet ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).signed =
      sched.signed ∪ EnumeratedNetwork.sealMessages transmits src ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).pendingm = sched.pendingm ∪
        (if sched.stable then EnumeratedNetwork.transmitMessages crypto addr transmits src
                               sched.time else ∅) := by
  unfold EnumeratedNetwork.schedTransmit
  split <;> simp_all

theorem schedHandle_eq {Argument Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : EnumeratedNetwork.Transition Argument Nonce) :
    (EnumeratedNetwork.schedHandle sched tr).stable = sched.stable ∧
    (EnumeratedNetwork.schedHandle sched tr).delay = sched.delay ∧
    (EnumeratedNetwork.schedHandle sched tr).time = sched.time ∧
    (EnumeratedNetwork.schedHandle sched tr).signed = sched.signed := by
  unfold EnumeratedNetwork.schedHandle
  split
  · simp
  · split
    · split <;> simp
    · simp
  · simp

theorem mem_sealMessages (transmits : Finset EnumeratedNetwork.Transmission) (src : Nat)
    (env : EnumeratedNetwork.Envelope) : env ∈ EnumeratedNetwork.sealMessages transmits src ↔
      ∃ tx ∈ transmits, ∃ i, i < tx.sigs.length ∧ env = ⟨src, tx.sigs[i]!⟩ := by
  simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn]
  constructor
  · rintro ⟨tx, htx, i, hi, rfl⟩; exact ⟨tx, htx, i, hi, rfl⟩
  · rintro ⟨tx, htx, i, hi, rfl⟩; exact ⟨tx, htx, i, hi, rfl⟩

theorem mem_transmitMessages {Nonce : Type}
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (transmits : Finset EnumeratedNetwork.Transmission)
    (src time : Nat) (evt : EnumeratedNetwork.MessageEvent) :
    evt ∈ EnumeratedNetwork.transmitMessages crypto addr transmits src time ↔
      ∃ tx ∈ transmits, ∃ dest, ((crypto.directory addr).keyOfAddress? tx.dest).bind
        crypto.members.rank? = some dest ∧
        evt = ⟨time, dest, src, tx.msg, tx.sigs⟩ :=
  EnumeratedNetwork.mem_transmitMessages crypto addr       transmits src time evt

theorem client_nextState_cases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    (st'.nodes = st.nodes ∧ st'.sched.signed = st.sched.signed ∧
      st'.sched.pendingm ⊆ st.sched.pendingm) ∨
    (∃ dest ctx l, tr = .local_ dest ctx l ∧ EnumeratedNetwork.TransitionOk st tr ∧
      let r := ClientImplementation.handleHelper codec st.nodes[dest]!.get!
        { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
            st.sched.signed
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest
              else 0)).atNodes
            st.nodes[dest]!.get!.params.dir,
          env := ∅, ctx := ctx, evt := EnumeratedNetwork.transitionEvent crypto tr }
      st' = { sched := EnumeratedNetwork.schedTransmit crypto
               addr (EnumeratedNetwork.schedHandle st.sched tr) r.2 dest,
              nodes := st.nodes.set dest (some r.1) }) := by
  intro st'
  by_cases h : ∃ dest ctx l, tr = .local_ dest ctx l ∧
      EnumeratedNetwork.TransitionOk st tr
  · obtain ⟨dest, ctx, l, rfl, hok⟩ := h
    right
    refine ⟨dest, ctx, l, rfl, hok, ?_⟩
    simp only [st']
    rw [nextState_local crypto (addr := addr) _ st dest ctx l hok]
    rfl
  · left
    exact nextState_other crypto (addr := addr) _ st tr h

theorem nextState_basic {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    st'.nodes.length = st.nodes.length ∧
    EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes ∧
    (∀ i : Nat, st'.nodes[i]!.isSome = st.nodes[i]!.isSome) ∧
    st.sched.signed ⊆ st'.sched.signed := by
  intro st'
  have hmap := ProofBuilder.nextState_map_isSome crypto
    addr (ClientImplementation.program.handle codec) st tr
  have hlen : st'.nodes.length = st.nodes.length := by
    simpa using congrArg List.length hmap
  refine ⟨hlen, ?_, ?_, ?_⟩
  · rw [ProofBuilder.network_honestNodes_eq_map,
        ProofBuilder.network_honestNodes_eq_map]
    exact hmap
  · intro i
    by_cases hi : i < st.nodes.length
    · have := congrArg (fun l => l[i]?) hmap
      simp only [List.getElem?_map] at this
      have hi' : i < st'.nodes.length := by rw [hlen]; exact hi
      rw [getElem!_pos st'.nodes i hi', getElem!_pos st.nodes i hi]
      rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at this
      simpa using this
    · have hi' : ¬ i < st'.nodes.length := by rw [hlen]; exact hi
      rw [getElem!_neg st'.nodes i hi', getElem!_neg st.nodes i hi]
  · rcases client_nextState_cases crypto (addr := addr) codec st
        tr with ⟨-, h, -⟩ | ⟨dest, ctx, l, rfl, -, h⟩
    · simp only [st', h]; exact le_refl _
    · simp only [st', h]
      rw [(schedTransmit_eq _ _ _ _).2.2.2.2.1, (schedHandle_eq _ _).2.2.2]
      exact Finset.subset_union_left

theorem voterIDs_mem (voters : List (NodeID × Signature))
    (x : NodeID) : x ∈ voterIDs voters ↔ ∃ p ∈ voters, p.1 = x := by
  simp only [voterIDs, Dafny.Set.mem_ofFn]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨voters[i], List.getElem_mem hi, by simp [getElem!_pos voters i hi]⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨i, hi, by simp [getElem!_pos voters i hi]⟩

theorem getElem!_set_eq {α : Type} [Inhabited α] (l : List α)
    (i j : Nat) (x : α) :
    (l.set j x)[i]! = if j = i ∧ j < l.length then x else l[i]! := by
  by_cases hi : i < l.length
  · rw [getElem!_pos (l.set j x) i (by simpa using hi), getElem!_pos l i hi,
        List.getElem_set]
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  · rw [getElem!_neg (l.set j x) i (by simpa using hi), getElem!_neg l i hi]
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]

theorem handleHelper_params (codec : Codec.Bytes ClientImplementation.Message)
    (node : ClientImplementation.Node)
    (rt : NodeRuntime.Input Buffer ClientAPI.Context LazySignature) :
    (ClientImplementation.handleHelper codec node rt).1.params =
      node.params := by
  simp only [ClientImplementation.handleHelper]
  repeat' split
  all_goals rfl

theorem nextState_params {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (i : Nat) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params := by
  intro st'
  rcases client_nextState_cases crypto (addr := addr) codec st
      tr with ⟨h, -, -⟩ | ⟨dest, ctx, l, rfl, -, h⟩
  · simp only [st', h]
  · simp only [st', h, getElem!_set_eq]
    split
    · rename_i hd; obtain ⟨rfl, -⟩ := hd
      simp only [Option.get!_some]
      exact handleHelper_params codec _ _
    · rfl

theorem interpretParams_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) : interpretParams
        (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
            tr).nodes = interpretParams st.nodes := by
  obtain ⟨hlen, hhon, hsome, -⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hp := nextState_params (addr := addr) crypto codec st tr
  simp only [interpretParams, hhon, hlen, hsome, hp]

theorem verify_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool)
    (signed signed' : Finset EnumeratedNetwork.Envelope) (h : signed ⊆ signed')
    (src : NodeID) (msg : EnumeratedNetwork.Message) (sig : EnumeratedNetwork.Signature)
    (hv : EnumeratedNetwork.verify crypto honest signed src msg sig () = true) :
    EnumeratedNetwork.verify crypto honest signed' src msg sig () = true := by
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hv ⊢
  exact ⟨hv.1, fun hh => h (hv.2 hh)⟩

theorem nodeVotersInvar_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st st' : ClientNetwork.State) (data : Runtime.Message)
    (voters : List (NodeID × Signature))
    (hlen : st'.nodes.length = st.nodes.length)
    (hhon : EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes)
    (hsig : st.sched.signed ⊆ st'.sched.signed)
    (h : NodeVotersInvar crypto codec st data voters) :
    NodeVotersInvar crypto codec st' data voters := by
  intro i hi
  obtain ⟨h1, h2, h3, h4⟩ := h i hi
  refine ⟨h1, h2, ?_, by rw [hlen]; exact h4⟩
  rw [hhon]
  exact verify_mono crypto _ _ _ hsig _ _ _ h3

theorem voterPartition_nil (size : Nat) :
    Partition.count (voterPartition size []) = 0 := by
  have : voterPartition size [] =
      Partition.noneN (voterPartition size []).length := by
    refine List.ext_getElem (by rw [Partition.noneN_spec]) (fun i h1 h2 => ?_)
    simp [voterPartition, Partition.noneN_eq, voterIDs_mem]
  exact (Partition.count_none _).1 this

theorem voterIDs_append (xs ys : List (NodeID × Signature)) :
    voterIDs (xs ++ ys) = voterIDs xs ∪ voterIDs ys := by
  ext x
  simp only [Finset.mem_union, voterIDs_mem, List.mem_append]
  constructor
  · rintro ⟨p, hp | hp, rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, Or.inl hp, rfl⟩
    · exact ⟨p, Or.inr hp, rfl⟩

theorem voterPartition_append_count (size : NodeID)
    (voters : List (NodeID × Signature)) (voter : NodeID)
    (sig : Signature) (h1 : voter ∉ voterIDs voters) (h2 : voter < size) :
    Partition.count (voterPartition size (voters ++ [(voter, sig)])) =
      Partition.count (voterPartition size voters) + 1 := by
  have hl : voter < (voterPartition size voters).length := by
    simp [voterPartition]; exact h2
  have hn : ¬ (voterPartition size voters)[voter] := by
    simp [voterPartition, h1]
  have heq : voterPartition size (voters ++ [(voter, sig)]) =
      (voterPartition size voters).set voter true := by
    apply List.ext_getElem
    · simp [voterPartition]
    · intro i hi1 hi2
      rw [List.getElem_set]
      simp only [voterPartition, Dafny.Seq.getElem_gen, voterIDs_append,
        Finset.mem_union, voterIDs_mem, List.mem_singleton]
      split
      · subst_vars; simp
      · rename_i hne; simp; intro h; exact absurd h hne
  rw [heq]
  exact ((Partition.set_ _ voter).1 hl hn).symm

theorem reachable_nodeVotersCollectionInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (id : NodeID)
    (data : Runtime.Message) (h1 : id < st.nodes.length)
    (h2 : st.nodes[id]!.isSome = true)
    (h3 : NodeInvar crypto addr codec st st.nodes[id]!.get! id) (h4 :
      let node := st.nodes[id]!.get!
      data ∈ node.voters
      →
      voterIDs (node.voters.get! data) ⊆ node.recvresp.keys ∧
      Partition.count (voterPartition st.nodes.length (node.voters.get! data)) =
        (node.voters.get! data).length ∧
      NodeVotersInvar crypto codec st data (node.voters.get! data)) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    let node' := st'.nodes[id]!.get!
    data ∈ node'.voters
    →
    voterIDs (node'.voters.get! data) ⊆ node'.recvresp.keys ∧
    Partition.count (voterPartition st'.nodes.length (node'.voters.get! data)) =
      (node'.voters.get! data).length ∧
    NodeVotersInvar crypto codec st' data (node'.voters.get! data) := by
  intro st' node'
  obtain ⟨hlen, hhon, -, hsig⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hsame : node'.voters = st.nodes[id]!.get!.voters →
      node'.recvresp = st.nodes[id]!.get!.recvresp →
      data ∈ node'.voters →
      voterIDs (node'.voters.get! data) ⊆ node'.recvresp.keys ∧
      Partition.count
        (voterPartition st'.nodes.length (node'.voters.get! data)) =
        (node'.voters.get! data).length ∧
      NodeVotersInvar crypto codec st' data (node'.voters.get! data) := by
    intro hv hr hd
    rw [hv] at hd
    obtain ⟨a, b, c⟩ := h4 hd
    rw [hv, hr, hlen]
    exact
        ⟨a, b, nodeVotersInvar_mono crypto codec st st' data _ hlen hhon hsig c⟩
  rcases client_nextState_cases crypto (addr := addr) codec st
      tr with ⟨h, -, -⟩ | ⟨dest, ctx, l, rfl, -, h⟩
  · have : node' = st.nodes[id]!.get! := by simp only [node', st', h]
    exact hsame (by rw [this]) (by rw [this])
  · by_cases hid : dest = id
    · subst hid
      have hn :
          node' = (ClientImplementation.handleHelper codec st.nodes[dest]!.get!
          { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest
                else 0)).atNodes
              st.nodes[dest]!.get!.params.dir,
            env := ∅, ctx := ctx, evt :=
              EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).1 := by
        simp only [node', st', h, getElem!_set_eq, h1, and_self, ↓reduceIte,
            Option.get!_some]
      rw [hn] at hsame ⊢
      generalize st.nodes[dest]!.get! = node at h3 h4 hsame ⊢
      rcases handleHelper_cases crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed
          (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) node
            ctx
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) h3.named with
        ⟨_, h, -⟩
            | ⟨_, _, -, -, -, -, h⟩ | ⟨_, _, -, -, -, h⟩ | ⟨_, -, -, -, -, h⟩ | ⟨_, -, -, -, h⟩ |
        ⟨_, _, _, -, -, -, -, h⟩
            | ⟨emsg, esigs, src, raw, ov, -, -, hraw, -, hsrc, hsize, -, hver, h⟩
      all_goals try (rw [h] at hsame ⊢; exact hsame rfl rfl)
      rw [h]
      dsimp only
      intro hd
      have hsz : node.params.size = st.nodes.length := h3.2.2.1
      have hsrc' : src < st'.nodes.length := by rw [hlen, ← hsz]; exact hsize
      have hver' : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st'.nodes)
          st'.sched.signed src raw esigs[0]! () = true := by
        rw [hhon]; exact verify_mono crypto _ _ _ hsig _ _ _ hver
      by_cases hdr : data = raw
      · subst hdr
        have hold : voterIDs
              (if h : data ∈ node.voters then node.voters.get data h else []) ⊆
              node.recvresp.keys ∧
            Partition.count (voterPartition st'.nodes.length
              (if h : data ∈ node.voters then node.voters.get data h else [])) =
              (if h : data ∈
                  node.voters then node.voters.get data h else []).length ∧
            NodeVotersInvar crypto codec st' data
              (if h : data ∈ node.voters then node.voters.get data h else []) :=
                by
          split
          next hm =>
            have hg : node.voters.get data hm = node.voters.get! data := by
              simp [Dafny.Map.get!, Dafny.Map.get_eq_get? _ _ hm]
            obtain ⟨a, b, c⟩ := h4 hm
            rw [hg, hlen]
            exact ⟨a, b, nodeVotersInvar_mono crypto codec st st' data _
                hlen hhon hsig c⟩
          · refine ⟨by simp [voterIDs, Dafny.Set.ofFn], voterPartition_nil _,
                        fun i hi => ?_⟩
            simp at hi
        generalize
          (if h : data ∈ node.voters then node.voters.get data h else []) =
          vlist at hold ⊢
        obtain ⟨hids, hcnt, hinv⟩ := hold
        have hnot : src ∉ voterIDs vlist :=
            fun hm => hsrc (by simpa using hids hm)
        simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some,
            Dafny.Map.keys_insert]
        refine ⟨?_, ?_, ?_⟩
        · rw [voterIDs_append]
          intro x hx
          simp only [Finset.mem_union, voterIDs_mem, List.mem_singleton] at hx
          rcases hx with hx | ⟨p, rfl, rfl⟩
          · exact Finset.mem_insert_of_mem (hids ((voterIDs_mem _ _).2 hx))
          · exact Finset.mem_insert_self _ _
        · rw [voterPartition_append_count _ _ _ _ hnot hsrc', hcnt,
            List.length_append, List.length_singleton]
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hil : i < vlist.length
          · have := hinv i hil
            simp only [getElem!_pos (vlist ++ [(src, esigs[0]!)]) i
                (by simp only [List.length_append, List.length_singleton]; exact
                     Nat.lt_succ_of_lt hil),
              List.getElem_append_left hil, ← getElem!_pos vlist i hil]
            exact this
          · have hieq : i = vlist.length :=
                Nat.le_antisymm (Nat.lt_succ_iff.1 hi) (Nat.not_lt.1 hil)
            subst hieq
            simp only [getElem!_pos (vlist ++ [(src, esigs[0]!)])
              vlist.length (by simp),
              List.getElem_append_right (le_refl _), Nat.sub_self,
                List.getElem_singleton]
            exact ⟨by simp [hraw], by simp [hraw], hver', hsrc'⟩
      · have hne : data ≠ raw := hdr
        simp only [Dafny.Map.mem_insert, hne, false_or] at hd
        generalize
          ((if h : raw ∈ node.voters then node.voters.get raw h else []) ++
          [(src, esigs[0]!)]) = vlist'
        have hg : (node.voters.insert raw vlist').get! data =
            node.voters.get! data := by
          simp [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne]
        rw [hg]
        obtain ⟨a, b, c⟩ := h4 hd
        refine ⟨?_, by rw [hlen]; exact b,
          nodeVotersInvar_mono crypto codec st st' data _ hlen hhon hsig c⟩
        rw [Dafny.Map.keys_insert]
        exact a.trans (Finset.subset_insert _ _)
    · have : node' = st.nodes[id]!.get! := by
        simp only [node', st', h, getElem!_set_eq, hid, false_and, ↓reduceIte]
      exact hsame (by rw [this]) (by rw [this])

theorem schedHandle_donet {Argument Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : EnumeratedNetwork.Transition Argument Nonce) (i : Nat) :
    (EnumeratedNetwork.schedHandle sched tr).donet.get? i = sched.donet.get? i ∨
    ∃ ctx etime, tr = .local_ i ctx (.timeout etime) ∧ etime ≤ sched.time ∧
      (i ∉ sched.donet ∨ etime > sched.donet.get! i) ∧
      (EnumeratedNetwork.schedHandle sched tr).donet.get? i = some etime := by
  unfold EnumeratedNetwork.schedHandle
  split
  · left; rfl
  next dest ctx etime =>
    split
    · split
      next h1 h2 =>
        by_cases hd : dest = i
        · subst hd
          right; exact ⟨ctx, etime, rfl, h1, h2, by simp⟩
        · left; simp [Dafny.Map.get?_insert_of_ne _ _ _ _ (Ne.symm hd)]
      · left; rfl
    · left; rfl
  · left; rfl

theorem nextState_donet {Node Context Nonce : Type} [Inhabited Node]
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Context Nonce) (i : Nat) :
    let st' := EnumeratedNetwork.nextState crypto addr handle st tr
    st'.sched.donet.get? i = st.sched.donet.get? i ∨
    ∃ ctx etime, tr = .local_ i ctx (.timeout etime) ∧ etime ≤ st.sched.time ∧
      (i ∉ st.sched.donet ∨ etime > st.sched.donet.get! i) ∧
      st'.sched.donet.get? i = some etime := by
  intro st'
  by_cases h : ∃ dest ctx l, tr = .local_ dest ctx l ∧
      EnumeratedNetwork.TransitionOk st tr
  · obtain ⟨dest, ctx, l, rfl, hok⟩ := h
    simp only [st']
    rw [nextState_local crypto (addr := addr) _ st dest ctx l hok]
    simp only [(schedTransmit_eq _ _ _ _).2.2.2.1]
    exact schedHandle_donet st.sched _ i
  · simp only [st']
    unfold EnumeratedNetwork.nextState
    split
    · split
      · exact schedHandle_donet st.sched _ i
      · exact schedHandle_donet st.sched _ i
      · left; rfl
    · split
      next g _ _ => cases g <;> (left; rfl)
      next dest ctx l hok1 _ => exact absurd ⟨dest, ctx, l, rfl, hok1⟩ h

theorem nextState_time {Node Context Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Context Nonce) :
    st.sched.time ≤ (EnumeratedNetwork.nextState crypto addr handle st tr).sched.time ∧
    ((match tr with | .local_ _ _ _ => True | .global _ => False) →
      (EnumeratedNetwork.nextState crypto addr handle st tr).sched.time = st.sched.time) := by
  obtain ⟨h1, -⟩ := NetworkSimplification.nextState_facts crypto addr handle st tr
  refine ⟨?_, fun hl => h1 (fun ⟨h, _⟩ => by subst h; exact hl)⟩
  by_cases hT : tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length
  · obtain ⟨rfl, hT⟩ := hT
    simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk, hT]
  · rw [h1 hT]

theorem reachable_nodesInvar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) :
    NodesInvar crypto addr codec
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
          tr) := by
  simp only [Invar, InvarHelper] at h2
  obtain ⟨-, hNI, -, -, -, -⟩ := h2
  generalize hst' :
    EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    = st'
  obtain ⟨hlen, hhon, hsomeEq, hsig⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hpar := interpretParams_next (addr := addr) crypto codec st tr
  have hparams := fun i => nextState_params (addr := addr) crypto codec st tr i
  have htime :=
      nextState_time (addr := addr) crypto (ClientImplementation.program.handle codec) st tr
  rw [hst'] at hlen hhon hsomeEq hsig hpar hparams htime
  rintro id ⟨hid, hsome⟩
  have hid0 : id < st.nodes.length := by rw [← hlen]; exact hid
  have hsome0 : st.nodes[id]!.isSome = true := by rw [← hsomeEq]; exact hsome
  have hI := hNI id ⟨hid0, hsome0⟩
  have hcoll :
      NodeVotersCollectionInvar crypto codec st' st'.nodes[id]!.get!.recvresp
      st'.nodes[id]!.get!.voters := by
    intro data hd
    have := reachable_nodeVotersCollectionInvar crypto (addr := addr) codec cparams st tr id
      data hid0 hsome0 hI (hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1 data)
    rw [hst'] at this
    exact this hd
  have hdon :=
      nextState_donet (addr := addr) crypto (ClientImplementation.program.handle codec) st tr
      id
  rw [hst'] at hdon
  have hnm := hI.named
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, -, c15, c16,
    c17⟩ := hI
  suffices hdyn :
      (st'.nodes[id]!.get!.cert.isNone = true →
          NodeNoSuperminority st'.nodes[id]!.get!) ∧
      st'.nodes[id]!.get!.sent ≤ st'.nodes[id]!.get!.time ∧
      (st'.nodes[id]!.get!.sendreqval.isSome = true ∧
        st'.nodes[id]!.get!.cert.isNone = true → st'.nodes[id]!.get!.time ≤
          st'.nodes[id]!.get!.sent + st'.nodes[id]!.get!.params.duration) ∧
      (st'.nodes[id]!.get!.time ≤ st'.sched.time) ∧
      (id ∉ st'.sched.donet → 0 = st'.nodes[id]!.get!.time) ∧
      (id ∈ st'.sched.donet ∧ st'.nodes[id]!.get!.sendreqval.isNone = true →
        0 = st'.nodes[id]!.get!.time) ∧
      (id ∈ st'.sched.donet → st'.sched.donet.get! id ≤ st'.sched.time) ∧
      (id ∈ st'.sched.donet ∧ st'.nodes[id]!.get!.sendreqval.isSome = true →
        st'.sched.donet.get! id = st'.nodes[id]!.get!.time) ∧
      NodeVotesInvar st'.nodes[id]!.get!.recvresp st'.nodes[id]!.get!.voters by
    obtain ⟨d5, d6, d7, d8, d9, d10, d11, d12, d13⟩ := hdyn
    exact ⟨by rw [hparams id, hpar]; exact c1, by rw
                                                   [hparams id, hpar]; exact c2,
      by rw [hparams id, hlen]; exact c3, by rw [hparams id]; exact c4, d5, d6,
                                                   d7, d8, d9, d10,
      d11, d12, d13, hcoll, by rw [hparams id]; exact c15,
      by rw [hparams id]; exact c16, by rw [hparams id]; exact c17⟩
  let D : ClientImplementation.Node → Prop := fun n =>
      (n.cert.isNone = true → NodeNoSuperminority n) ∧
      n.sent ≤ n.time ∧
      (n.sendreqval.isSome = true ∧ n.cert.isNone = true → n.time ≤ n.sent +
          n.params.duration) ∧
      (n.time ≤ st'.sched.time) ∧
      (id ∉ st'.sched.donet → 0 = n.time) ∧
      (id ∈ st'.sched.donet ∧ n.sendreqval.isNone = true → 0 = n.time) ∧
      (id ∈ st'.sched.donet → st'.sched.donet.get! id ≤ st'.sched.time) ∧
      (id ∈ st'.sched.donet ∧ n.sendreqval.isSome = true →
          st'.sched.donet.get! id = n.time) ∧
      NodeVotesInvar n.recvresp n.voters
  show D st'.nodes[id]!.get!
  revert hnm
  generalize hnode : st.nodes[id]!.get! = node at c5 c6 c7 c8 c9 c10 c11 c12 c13
  intro hnm
  have hkeep : ∀ n : ClientImplementation.Node, n.cert = node.cert →
      n.sent = node.sent → n.time = node.time → n.sendreqval = node.sendreqval →
        n.params = node.params →
      n.recvresp = node.recvresp → n.voters = node.voters →
      st'.sched.donet.get? id = st.sched.donet.get? id → D n := by
    intro n hc hs ht hr hp hrr hv hd
    have hmem : id ∈ st'.sched.donet ↔ id ∈ st.sched.donet := by
      simp only [Dafny.Map.mem_iff_get?_isSome, hd]
    have hget : st'.sched.donet.get! id = st.sched.donet.get! id := by
      simp only [Dafny.Map.get!, hd]
    have hns : NodeNoSuperminority n ↔ NodeNoSuperminority node := by
      simp only [NodeNoSuperminority, NodeNoSuperminorityFor, hp, hv]
    simp only [D, hc, hs, ht, hr, hp, hrr, hv, hmem, hget, hns]
    exact ⟨c5, c6, c7, c8.trans htime.1, c9, c10, fun h =>
        (c11 h).trans htime.1, c12, c13⟩
  by_cases hA : ∃ ctx l, tr = .local_ id ctx l ∧ EnumeratedNetwork.TransitionOk st tr
  · obtain ⟨ctx, l, rfl, hok⟩ := hA
    have hst :=
        nextState_local (addr := addr) crypto (ClientImplementation.program.handle codec)
        st id ctx l hok
    rw [hst'] at hst
    have hn :
        st'.nodes[id]!.get! = (ClientImplementation.handleHelper codec node
        { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
            st.sched.signed
            (if id ∈ st.sched.donet then st.sched.donet.get! id else 0)).atNodes
            node.params.dir,
          env := ∅, ctx := ctx, evt :=
            EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l) }).1 := by
      rw [hst, ← hnode]
      simp only [getElem!_set_eq, hid0, and_self, ↓reduceIte, Option.get!_some]
      rfl
    rw [hn]
    have hT := (hok : EnumeratedNetwork.TransitionOk st (.local_ id ctx l)).2.2
    generalize hT0 :
        (if id ∈ st.sched.donet then st.sched.donet.get! id else 0) = T0
    rcases l with _ | etime | ⟨created, src, msg, presigs⟩
    ·
      have hd : st'.sched.donet.get? id = st.sched.donet.get? id := by
        rcases hdon with h | ⟨_, _, h, -⟩
        · exact h
        · cases h
      rcases handleHelper_cases crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed T0 node ctx
            (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx .interrupt)) hnm
          with
        ⟨_, h, -⟩
            | ⟨view, val, -, -, -, hnone, h⟩ | ⟨_, _, -, -, -, h⟩ | ⟨_, he, -⟩ |
        ⟨_, he, -⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, _, _, _, he, -⟩
      · rw [h]; exact hkeep _ rfl rfl rfl rfl rfl rfl rfl hd
      · rw [h]
        have hmem : id ∈ st'.sched.donet ↔ id ∈ st.sched.donet := by
          simp only [Dafny.Map.mem_iff_get?_isSome, hd]
        have hget : st'.sched.donet.get! id = st.sched.donet.get! id := by
          simp only [Dafny.Map.get!, hd]
        have hn0 : node.sendreqval.isNone = true := by simp [hnone]
        simp only [D, hmem, hget]
        refine ⟨c5, le_refl _, fun _ => Nat.le_add_right _ _, ?_,
            ?_, by simp, ?_, ?_, c13⟩
        · apply le_trans _ htime.1
          rw [← hT0]
          split <;> split
          · exact c11 ‹_›
          · exact c8
          · exact absurd ‹_› (Nat.not_lt_zero _)
          · exact c8
        · intro hm
          simp only [← hT0, hm, ↓reduceIte, ← c9 hm]
          simp
        · exact fun hm => (c11 hm).trans htime.1
        · rintro ⟨hm, -⟩
          simp only [← hT0, hm, ↓reduceIte, ← c10 ⟨hm, hn0⟩]
          split
          · rfl
          · rename_i hlt; exact (Nat.eq_zero_of_not_pos hlt)
      · rw [h]; exact hkeep _ rfl rfl rfl rfl rfl rfl rfl hd
      all_goals simp [EnumeratedNetwork.transitionEvent] at he
    ·
      have hle : etime ≤ st.sched.time := hT
      have hdonT : st'.sched.donet = if id ∉ st.sched.donet ∨
          etime > st.sched.donet.get! id then
          st.sched.donet.insert id etime else st.sched.donet := by
        rw [hst, (schedTransmit_eq _ _ _ _).2.2.2.1]
        simp only [EnumeratedNetwork.schedHandle, hle, ↓reduceIte]
        split <;> rfl
      have hsched' : st.sched.time ≤ st'.sched.time := htime.1
      have hTO : node.sendreqval.isSome = true →
          let t := if etime > node.time then etime else node.time
          (t ≤ st'.sched.time) ∧
          (id ∉ st'.sched.donet → 0 = t) ∧
          (id ∈ st'.sched.donet → st'.sched.donet.get! id ≤ st'.sched.time) ∧
          (id ∈ st'.sched.donet → st'.sched.donet.get! id = t) := by
        intro hns t
        simp only [t, hdonT]
        refine ⟨?_, ?_, ?_, ?_⟩
        · split <;> (unfold Time at *; omega)
        · split
          · simp
          · rename_i hc; simp only [not_or, not_not]
                at hc; exact fun h => absurd hc.1 h
        · split
          · simp only [Dafny.Map.mem_insert, true_or, Dafny.Map.get!,
              Dafny.Map.get?_insert, Option.get!_some, forall_const]
            exact hle.trans hsched'
          · exact fun hm => (c11 hm).trans hsched'
        · intro _
          by_cases hm : id ∈ st.sched.donet
          · have := c12 ⟨hm, hns⟩
            by_cases hgt : etime > st.sched.donet.get! id
            · simp only [Dafny.Map.get!] at this hgt ⊢
              simp only [hgt, or_true, ↓reduceIte, Dafny.Map.get?_insert,
                  Option.get!_some]
              split <;> (unfold Time at *; omega)
            · simp only [Dafny.Map.get!] at this hgt ⊢
              simp only [hm, not_true_eq_false, hgt, or_self, ↓reduceIte]
              split <;> (unfold Time at *; omega)
          · have := c9 hm
            simp only [hm, not_false_eq_true, true_or, ↓reduceIte,
              Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
            split <;> (unfold Time at *; omega)
      rcases handleHelper_cases crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed T0 node ctx
            (EnumeratedNetwork.transitionEvent crypto
              (.local_ id ctx (.timeout etime))) hnm with
        ⟨_, h, hnone⟩
            | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨e, he, hs, hlt, hcert, h⟩ |
        ⟨e, he, hs, hnlt, h⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, _, _, _, he, -⟩
      ·
        have hn0 : node.sendreqval.isSome = false := hnone etime rfl
        rw [h]
        by_cases hc : id ∉ st.sched.donet ∨ etime > st.sched.donet.get! id
        · show D { node with view := _ }
          simp only [D, hdonT, hc, ↓reduceIte]
          refine ⟨c5, c6, c7, c8.trans hsched', by simp, ?_, ?_, ?_, c13⟩
          · rintro ⟨-, hnn⟩
            by_cases hm : id ∈ st.sched.donet
            · exact c10 ⟨hm, hnn⟩
            · exact c9 hm
          · intro _
            simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
            exact hle.trans hsched'
          · rintro ⟨-, hs⟩
            rw [hn0] at hs
            exact absurd hs Bool.false_ne_true
        · have hd : st'.sched.donet.get? id = st.sched.donet.get? id := by
            simp only [hdonT, hc, ↓reduceIte]
          exact hkeep _ rfl rfl rfl rfl rfl rfl rfl hd
      · simp [EnumeratedNetwork.transitionEvent] at he
      · simp [EnumeratedNetwork.transitionEvent] at he
      · simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.timeout.injEq] at he
        subst he
        rw [h]
        obtain ⟨t8, t9, t11, t12⟩ := hTO hs
        have hs' : node.sendreqval.isNone = false := by
          cases hx : node.sendreqval <;>
            simp only [hx, Option.isSome_none, Option.isNone_some,
                Bool.false_eq_true] at hs ⊢
        exact ⟨c5, le_refl _, fun _ => Nat.le_add_right _ _, t8, t9,
          fun h => absurd (hs' ▸ h.2) Bool.false_ne_true, t11,
            fun h => t12 h.1, c13⟩
      · simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.timeout.injEq] at he
        subst he
        rw [h]
        obtain ⟨t8, t9, t11, t12⟩ := hTO hs
        have hs' : node.sendreqval.isNone = false := by
          cases hx : node.sendreqval <;>
            simp only [hx, Option.isSome_none, Option.isNone_some,
                Bool.false_eq_true] at hs ⊢
        refine
          ⟨c5, ?_, ?_, t8, t9, fun h => absurd (hs' ▸ h.2) Bool.false_ne_true,
          t11, fun h => t12 h.1, c13⟩
        · show node.sent ≤ (if etime > node.time then etime else node.time)
          split <;> (unfold Time at *; omega)
        · rintro ⟨-, hc⟩
          have hc' :
              node.cert = none := by simpa [Option.isNone_iff_eq_none] using hc
          have := fun hl => hnlt ⟨hl, hc'⟩
          show (if etime > node.time then etime else node.time) ≤ node.sent +
              node.params.duration
          exact Nat.le_of_not_lt this
      · simp [EnumeratedNetwork.transitionEvent] at he
      · simp [EnumeratedNetwork.transitionEvent] at he
    ·
      have hd : st'.sched.donet.get? id = st.sched.donet.get? id := by
        rcases hdon with h | ⟨_, _, h, -⟩
        · exact h
        · cases h
      have hmem : id ∈ st'.sched.donet ↔ id ∈ st.sched.donet := by
        simp only [Dafny.Map.mem_iff_get?_isSome, hd]
      have hget : st'.sched.donet.get! id = st.sched.donet.get! id := by
        simp only [Dafny.Map.get!, hd]
      rcases handleHelper_cases crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed T0 node ctx
            (EnumeratedNetwork.transitionEvent crypto
              (.local_ id ctx (.message created src msg presigs))) hnm
          with
        ⟨_, h, -⟩
            | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, _, -, -, -, -, h⟩ |
        ⟨emsg, esigs, rsrc, raw, ov, -, -, -, -, hnin, -, -, -, h⟩
      · rw [h]; exact hkeep _ rfl rfl rfl rfl rfl rfl rfl hd
      · simp [EnumeratedNetwork.transitionEvent] at he
      · simp [EnumeratedNetwork.transitionEvent] at he
      · simp [EnumeratedNetwork.transitionEvent] at he
      · simp [EnumeratedNetwork.transitionEvent] at he
      · rw [h]; exact hkeep _ rfl rfl rfl rfl rfl rfl rfl hd
      · rw [h]
        generalize hvl :
          (if h : raw ∈ node.voters then node.voters.get raw h else []) = vlist
          at h ⊢
        have hcert : ∀ c, (if (Quorum.superminority node.params.size
              (vlist ++ [(rsrc, esigs[0]!)]).length && node.cert.isNone) =
                true then
              some c else node.cert).isNone = true →
            node.cert = none ∧
            ¬ Quorum.superminority node.params.size
              (vlist ++ [(rsrc, esigs[0]!)]).length = true := by
          intro c hc
          split at hc
          · simp at hc
          next hq =>
            have hn : node.cert =
                none := by simpa [Option.isNone_iff_eq_none] using hc
            simp only [hn, Option.isNone_none, Bool.and_true] at hq
            exact ⟨hn, hq⟩
        refine ⟨?_, c6, ?_, c8.trans htime.1, ?_, ?_, ?_, ?_, ?_⟩
        · intro hc data hdm
          obtain ⟨hn, hq⟩ := hcert _ hc
          show ¬ Quorum.superminority node.params.size
            ((node.voters.insert raw (vlist ++ [(rsrc, esigs[0]!)])).get!
                data).length = true
          by_cases hdr : data = raw
          · subst hdr
            simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
            exact hq
          · have hdm' : data ∈ node.voters := by simpa [hdr] using hdm
            have := c5 (by simp [hn]) data hdm'
            simpa [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hdr]
                using this
        · rintro ⟨hs, hc⟩
          exact c7 ⟨hs, by simp [(hcert _ hc).1]⟩
        · rw [hmem]; exact c9
        · rw [hmem]; exact c10
        · rw [hmem, hget]; exact fun hm => (c11 hm).trans htime.1
        · rw [hmem, hget]; exact c12
        ·
          intro s hs
          show (((node.recvresp.insert rsrc (raw, esigs[0]!)).get! s).1 ∈
              node.voters.insert raw (vlist ++ [(rsrc, esigs[0]!)])) ∧
            s ∈ voterIDs
              ((node.voters.insert raw (vlist ++ [(rsrc, esigs[0]!)])).get!
              ((node.recvresp.insert rsrc (raw, esigs[0]!)).get! s).1)
          by_cases hsr : s = rsrc
          · subst hsr
            simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some,
              Dafny.Map.mem_insert, true_or, true_and, voterIDs_append,
                Finset.mem_union]
            right
            simp [voterIDs_mem]
          · have hs' : s ∈ node.recvresp := by simpa [hsr] using hs
            obtain ⟨a, b⟩ := c13 s hs'
            have hg : (node.recvresp.insert rsrc (raw, esigs[0]!)).get! s =
                node.recvresp.get! s := by
              simp [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hsr]
            rw [hg]
            refine ⟨by simp [a], ?_⟩
            by_cases hdr : (node.recvresp.get! s).1 = raw
            · rw [hdr] at a b ⊢
              simp only [Dafny.Map.get!, Dafny.Map.get?_insert,
                Option.get!_some, voterIDs_append, Finset.mem_union]
              left
              rw [← hvl]
              simp only [a, ↓reduceDIte]
              simpa [Dafny.Map.get!, Dafny.Map.get_eq_get? _ _ a] using b
            · have := Dafny.Map.get?_insert_of_ne node.voters raw
                (node.recvresp.get! s).1 (vlist ++ [(rsrc, esigs[0]!)]) hdr
              simp only [Dafny.Map.get!] at this b ⊢
              rw [this]
              exact b
  · have hn : st'.nodes[id]!.get! = node := by
      rw [← hnode]
      rcases client_nextState_cases crypto (addr := addr) codec st
          tr with ⟨hn, -, -⟩ | ⟨dest, ctx, l, rfl, hok, hst⟩
      · rw [← hst', hn]
      · have hne : dest ≠ id := fun h => hA ⟨ctx, l, by rw [h], hok⟩
        rw [← hst', hst]
        simp only [getElem!_set_eq, hne, false_and, ↓reduceIte]
    have hd : st'.sched.donet.get? id = st.sched.donet.get? id := by
      rcases hdon with h | ⟨ctx, etime, rfl, hle, -, -⟩
      · exact h
      · exact absurd ⟨ctx, _, rfl, ⟨hid0, hsome0, hle⟩⟩ hA
    rw [hn]
    exact hkeep node rfl rfl rfl rfl rfl rfl rfl hd

theorem handleHelper_tx {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (node : ClientImplementation.Node) (ctx : ClientAPI.Context) (evt : Event)
    (hp : NodeNamed crypto addr honest node) :
    let r := ClientImplementation.handleHelper codec node
      { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes
          node.params.dir, env := ∅, ctx :=
          ctx, evt := evt }
    ∀ tx ∈ r.2, (∃ val, tx.msg = codec.enc (.request val) ∧ tx.sigs = [tx.msg] ∧
        r.1.sendreqval = some val) ∨
      (∃ oval, tx.dest = node.params.dir.address! node.params.client ∧ tx.msg =
          codec.enc (.response node.params.id (codec.enc (.rawResponse oval))) ∧
        tx.sigs = [codec.enc (.rawResponse oval)] ∧
          r.1.sendrespval = some oval) := by
  intro r tx htx
  rcases handleHelper_cases crypto (addr := addr) codec honest signed time node ctx evt hp with
    ⟨_, h, -⟩
        | ⟨_, val, -, -, -, -, h⟩ | ⟨_, oval, -, -, -, h⟩ | ⟨_, -, hs, -, -, h⟩ |
    ⟨_, -, -, -, h⟩
        | ⟨_, _, _, -, -, -, -, h⟩ | ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, h⟩ <;>
    simp only [r, h] at htx ⊢
  · simp at htx
  · left; simp only [Finset.mem_singleton]
        at htx; subst htx; exact ⟨val, rfl, rfl, rfl⟩
  · right; simp only [Finset.mem_singleton]
        at htx; subst htx; exact ⟨oval, rfl, rfl, rfl, rfl⟩
  · left
    simp only [Dafny.Set.mem_ofFn] at htx
    obtain ⟨i, -, rfl⟩ := htx
    refine ⟨node.sendreqval.get!, rfl, rfl, ?_⟩
    cases hx : node.sendreqval <;> simp_all
  · simp at htx
  · revert htx
    cases hx : node.sendrespval with
    | none => simp
    | some v =>
      intro htx
      simp only [Finset.mem_singleton] at htx; subst htx
      right; exact ⟨v, rfl, rfl, rfl, rfl⟩
  · simp at htx

theorem nextState_new {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    (∀ mevt ∈ st'.sched.pendingm, mevt ∈ st.sched.pendingm ∨
      ∃ dest ctx l, tr = .local_ dest ctx l ∧ EnumeratedNetwork.TransitionOk st tr ∧
        st.sched.stable = true ∧
        ∃ tx ∈ (ClientImplementation.handleHelper codec st.nodes[dest]!.get!
          { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest
                else 0)).atNodes
              st.nodes[dest]!.get!.params.dir,
            env := ∅, ctx := ctx, evt := EnumeratedNetwork.transitionEvent crypto tr }).2,
          ∃ tdest, ((crypto.directory addr).keyOfAddress? tx.dest).bind
            crypto.members.rank? = some tdest ∧
          mevt = ⟨st.sched.time, tdest, dest, tx.msg, tx.sigs⟩) ∧
    (∀ env ∈ st'.sched.signed, env ∈ st.sched.signed ∨
      ∃ dest ctx l, tr = .local_ dest ctx l ∧ EnumeratedNetwork.TransitionOk st tr ∧
        ∃ tx ∈ (ClientImplementation.handleHelper codec st.nodes[dest]!.get!
          { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest
                else 0)).atNodes
              st.nodes[dest]!.get!.params.dir,
            env := ∅, ctx := ctx, evt := EnumeratedNetwork.transitionEvent crypto tr }).2,
          ∃ i, i < tx.sigs.length ∧ env = ⟨dest, tx.sigs[i]!⟩) := by
  intro st'
  rcases client_nextState_cases crypto (addr := addr) codec st
      tr with ⟨-, hs, hp⟩ | ⟨dest, ctx, l, rfl, hok, h⟩
  · exact ⟨fun mevt hm => Or.inl (hp hm), fun env he => Or.inl (hs ▸ he)⟩
  · obtain ⟨ht1, -, ht3, -, ht5, ht6⟩ := schedTransmit_eq crypto (addr := addr)
      (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
        (ClientImplementation.handleHelper codec
        st.nodes[dest]!.get!
          { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest
                else 0)).atNodes
              st.nodes[dest]!.get!.params.dir,
            env := ∅, ctx := ctx, evt :=
              EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).2
        dest
    obtain ⟨hh1, -, hh3, hh4⟩ := schedHandle_eq st.sched
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          ClientAPI.Context Nonce)
    have hsub := (NetworkSimplification.schedHandle_facts st.sched
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          ClientAPI.Context Nonce)).2.2.1
    refine ⟨fun mevt hm => ?_, fun env he => ?_⟩
    · simp only [st', h, ht6, Finset.mem_union, hh1, hh3] at hm
      rcases hm with hm | hm
      · exact Or.inl (hsub hm)
      · split at hm
        next hstab =>
          rw [mem_transmitMessages] at hm
          exact Or.inr ⟨dest, ctx, l, rfl, hok, hstab, hm⟩
        · simp at hm
    · simp only [st', h, ht5, Finset.mem_union, hh4] at he
      rcases he with he | he
      · exact Or.inl he
      · rw [mem_sealMessages] at he
        exact Or.inr ⟨dest, ctx, l, rfl, hok, he⟩

theorem nextState_sealed {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      (.local_ dest ctx l)
    ∀ tx ∈ (ClientImplementation.handleHelper codec st.nodes[dest]!.get!
          { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest
                else 0)).atNodes
              st.nodes[dest]!.get!.params.dir,
            env := ∅, ctx := ctx,
            evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).2,
      (∀ i, i < tx.sigs.length → (⟨dest, tx.sigs[i]!⟩ : EnumeratedNetwork.Envelope) ∈
          st'.sched.signed) ∧
      (st.sched.stable = true → ∀ tdest,
        ((crypto.directory addr).keyOfAddress? tx.dest).bind
          crypto.members.rank? = some tdest →
        (⟨st.sched.time, tdest, dest, tx.msg, tx.sigs⟩ :
          EnumeratedNetwork.MessageEvent) ∈ st'.sched.pendingm) := by
  intro st' tx htx
  have h := nextState_local (addr := addr) crypto (ClientImplementation.program.handle codec)
      st dest ctx l hok
  obtain ⟨ht1, -, ht3, -, ht5, ht6⟩ := schedTransmit_eq crypto (addr := addr)
      (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
        (ClientImplementation.handleHelper codec
        st.nodes[dest]!.get!
          { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if dest ∈ st.sched.donet then st.sched.donet.get! dest
                else 0)).atNodes
              st.nodes[dest]!.get!.params.dir,
            env := ∅, ctx := ctx, evt :=
              EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).2
        dest
  obtain ⟨hh1, -, hh3, -⟩ := schedHandle_eq st.sched
    (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
        ClientAPI.Context Nonce)
  refine ⟨fun i hi => ?_, fun hstab tdest htd => ?_⟩
  · simp only [st', h, ClientImplementation.program,
        ClientImplementation.handle, Runtime.Input.atNodes]
    rw [ht5]
    exact Finset.mem_union_right _
        ((mem_sealMessages _ _ _).2 ⟨tx, htx, i, hi, rfl⟩)
  · simp only [st', h, ClientImplementation.program,
        ClientImplementation.handle, Runtime.Input.atNodes]
    rw [ht6, hh1, hh3]
    simp only [hstab, ↓reduceIte]
    exact Finset.mem_union_right _
        ((mem_transmitMessages _ _ _ _ _).2 ⟨tx, htx, tdest, htd, rfl⟩)

theorem dec_enc (codec : Codec.Bytes ClientImplementation.Message)
    (h : Codec.Invertible codec)
    (x : ClientImplementation.Message) : codec.dec (codec.enc x) = some x := by
  have := h x
  simpa [Codec.invertibleFor] using this

theorem reachable_invar_clientPendingRequests {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) (h3 :
      let st' :=
        EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
        tr
      let params := interpretParams st'.nodes
      params.client < st'.nodes.length ∧
        st'.nodes[params.client]!.isSome = true) :
    ClientPendingRequests crypto codec
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
          tr) := by
  simp only [Invar, InvarHelper] at h2
  obtain ⟨-, hNI, -, -, -, hcl⟩ := h2
  obtain ⟨hlen, -, hsomeEq, hsig⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hpar := interpretParams_next (addr := addr) crypto codec st tr
  have hnew := nextState_new (addr := addr) crypto codec st tr
  obtain ⟨htick, hdelay, -⟩ := NetworkSimplification.nextState_facts crypto
    addr (ClientImplementation.program.handle codec) st tr
  have htime :=
      nextState_time (addr := addr) crypto (ClientImplementation.program.handle codec) st tr
  simp only at h3 hlen hsomeEq hsig hpar hnew htick hdelay htime
  generalize hst' :
    EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    = st' at h3 hlen hsomeEq hsig hpar hnew htick hdelay htime
  rw [hpar] at h3
  obtain ⟨-, -, hCPR⟩ :=
      hcl ⟨by rw [← hlen]; exact h3.1, by rw [← hsomeEq]; exact h3.2⟩
  intro mevt hm
  obtain ⟨hm, hsrc⟩ := hm
  rw [hpar] at hsrc
  rcases hnew.1 mevt
      hm with hold | ⟨dest, ctx, l, rfl, hok, hstab, tx, htx, _, -, rfl⟩
  · obtain ⟨hdec, hmatch⟩ := hCPR mevt ⟨hold, hsrc⟩
    refine ⟨hdec, ?_⟩
    revert hmatch
    rcases codec.dec
        mevt.msg with _ | ⟨v⟩ | ⟨s, r⟩ | ⟨o⟩ <;> simp only [imp_self]
    rintro ⟨hs, hsg, hcr, hdl⟩
    refine ⟨hs, hsig hsg, hcr.trans htime.1, fun hdst => ?_⟩
    rw [hdelay]
    by_cases hT : tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length
    · obtain ⟨rfl, hT⟩ := hT
      have := hT.1 mevt ⟨hold, by rw [← hlen]; exact hdst⟩
      have ht' : st'.sched.time = st.sched.time + 1 := by
        rw [← hst']; simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk, hT]
      rw [ht']; unfold Time at *; omega
    · rw [htick hT]; exact hdl (by rw [← hlen]; exact hdst)
  · have hseal := nextState_sealed (addr := addr) crypto codec st dest ctx l hok tx htx
    simp only [hst'] at hseal
    have hlt : st'.sched.time = st.sched.time := htime.2 trivial
    rcases handleHelper_tx crypto (addr := addr) codec _ _ _ _ ctx _
        (hNI _ ⟨hok.1, hok.2.1⟩).named tx htx with
      ⟨val, hmsg, hsigs, -⟩ | ⟨oval, -, hmsg, -, -⟩
    · simp only [hmsg, dec_enc codec h1, Option.isSome_some, true_and]
      refine ⟨hmsg ▸ hsigs, ?_, hlt ▸ le_refl _, fun _ => ?_⟩
      · have := hseal.1 0 (by rw [hsigs]; simp)
        rw [hsigs] at this
        simpa [hmsg] using this
      · rw [hlt]; unfold Time at *; omega
    · simp only [hmsg, dec_enc codec h1, Option.isSome_some, true_and]

theorem handleHelper_keep (codec : Codec.Bytes ClientImplementation.Message)
    (node : ClientImplementation.Node)
    (rt : NodeRuntime.Input Buffer ClientAPI.Context LazySignature) :
    let r := ClientImplementation.handleHelper codec node rt
    (node.sendreqval.isSome = true → r.1.sendreqval = node.sendreqval) ∧
    (node.sendrespval.isSome = true → r.1.sendrespval = node.sendrespval) ∧
    (node.recvreq.isSome = true → r.1.recvreq = node.recvreq) := by
  intro r
  simp only [r, ClientImplementation.handleHelper]
  repeat' split
  all_goals simp_all

theorem nextState_keep {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) (i : Nat) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    (st.nodes[i]!.get!.sendreqval.isSome = true →
      st'.nodes[i]!.get!.sendreqval = st.nodes[i]!.get!.sendreqval) ∧
    (st.nodes[i]!.get!.sendrespval.isSome = true →
      st'.nodes[i]!.get!.sendrespval = st.nodes[i]!.get!.sendrespval) ∧
    (st.nodes[i]!.get!.recvreq.isSome = true →
      st'.nodes[i]!.get!.recvreq = st.nodes[i]!.get!.recvreq) := by
  intro st'
  rcases client_nextState_cases crypto (addr := addr) codec st
      tr with ⟨h, -, -⟩ | ⟨dest, ctx, l, rfl, -, h⟩
  · simp only [st', h, implies_true, and_self]
  · simp only [st', h, getElem!_set_eq]
    split
    · rename_i hd; obtain ⟨rfl, -⟩ := hd
      simp only [Option.get!_some]
      exact handleHelper_keep codec _ _
    · simp only [implies_true, and_self]

theorem reachable_invar_clientValidEnvelopes {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) (h3 :
      let st' :=
        EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
        tr
      let params := interpretParams st'.nodes
      params.client < st'.nodes.length ∧
        st'.nodes[params.client]!.isSome = true) :
    let st' :=
      EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    let params := interpretParams st'.nodes
    let cnode' := st'.nodes[params.client]!.get!
    ClientValidEnvelopes codec st' cnode'.sendreqval := by
  simp only [Invar, InvarHelper] at h2
  obtain ⟨-, hNI, -, -, -, hcl⟩ := h2
  obtain ⟨hlen, -, hsomeEq, hsig⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hpar := interpretParams_next (addr := addr) crypto codec st tr
  have hnew := nextState_new (addr := addr) crypto codec st tr
  have hkeep :=
      nextState_keep (addr := addr) crypto codec st tr (interpretParams st.nodes).client
  simp only at h3 hlen hsomeEq hsig hpar hnew hkeep ⊢
  generalize hst' :
    EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    = st' at h3 hlen hsomeEq hsig hpar hnew hkeep ⊢
  rw [hpar] at h3 ⊢
  have hc0 : (interpretParams st.nodes).client <
      st.nodes.length := by rw [← hlen]; exact h3.1
  have hs0 : st.nodes[(interpretParams st.nodes).client]!.isSome = true := by
    rw [← hsomeEq]; exact h3.2
  obtain ⟨-, hCVE, -⟩ := hcl ⟨hc0, hs0⟩
  intro env henv
  obtain ⟨he, hsrc⟩ := henv
  rw [hpar] at hsrc
  rcases hnew.2 env he with hold | ⟨dest, ctx, l, rfl, hok, tx, htx, i, hi, rfl⟩
  · obtain ⟨hdec, hmatch⟩ := hCVE env ⟨hold, hsrc⟩
    refine ⟨hdec, ?_⟩
    revert hmatch
    rcases codec.dec
        env.msg with _ | ⟨v⟩ | ⟨s, r⟩ | ⟨o⟩ <;> simp only [imp_self]
    rintro ⟨hs, henc, hv⟩
    rw [hkeep.1 hs]
    exact ⟨hs, henc, hv⟩
  · simp only at hsrc
    subst hsrc
    have hn : st'.nodes[(interpretParams st.nodes).client]!.get! =
        (ClientImplementation.handleHelper codec
          st.nodes[(interpretParams st.nodes).client]!.get!
          { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed
              (if (interpretParams st.nodes).client ∈ st.sched.donet then
                st.sched.donet.get! (interpretParams st.nodes).client
                  else 0)).atNodes
              st.nodes[(interpretParams st.nodes).client]!.get!.params.dir,
            env := ∅, ctx := ctx,
            evt := EnumeratedNetwork.transitionEvent crypto
              (.local_ (interpretParams st.nodes).client ctx l) }).1 := by
      rw [← hst', nextState_local crypto (addr := addr) _ st _ ctx l hok]
      simp only [getElem!_set_eq, hc0, and_self, ↓reduceIte, Option.get!_some]
      rfl
    rw [hn]
    rcases handleHelper_tx crypto (addr := addr) codec _ _ _ _ ctx _
        (hNI _ ⟨hok.1, hok.2.1⟩).named tx htx with
      ⟨val, hmsg, hsigs, hval⟩ | ⟨oval, -, -, hsigs, -⟩
    · have hi0 : i = 0 := by rw [hsigs] at hi; simpa using hi
      subst hi0
      simp only [hsigs, hmsg, List.getElem!_cons_zero, dec_enc codec h1,
        Option.isSome_some, hval, Option.get!_some, and_self]
    · have hi0 : i = 0 := by rw [hsigs] at hi; simpa using hi
      subst hi0
      simp only [hsigs, List.getElem!_cons_zero, dec_enc codec h1,
          Option.isSome_some, true_and]

theorem nextState_stable {Node Context Nonce : Type} [Inhabited Node]
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Context Nonce) (h : st.sched.stable = true) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).sched.stable = true := by
  by_cases hl : ∃ dest ctx l, tr = .local_ dest ctx l ∧
      EnumeratedNetwork.TransitionOk st tr
  · obtain ⟨dest, ctx, l, rfl, hok⟩ := hl
    rw [nextState_local crypto (addr := addr) _ st dest ctx l hok]
    simp only [(schedTransmit_eq _ _ _ _).1, (schedHandle_eq _ _).1, h]
  · unfold EnumeratedNetwork.nextState
    split
    · split <;> simp only [(schedHandle_eq _ _).1, h]
    · split
      next g _ _ => cases g <;> simp [h]
      next dest ctx l hok1 _ => exact absurd ⟨dest, ctx, l, rfl, hok1⟩ hl

theorem seqHonest_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce) : AbstractClient.seqHonest
        (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
            tr).nodes = AbstractClient.seqHonest st.nodes := by
  have := ProofBuilder.nextState_map_isSome crypto
    addr (ClientImplementation.program.handle codec) st tr
  have hs : ∀ l : List (Option ClientImplementation.Node),
      AbstractClient.seqHonest l = l.map Option.isSome := by
    intro l; apply List.ext_getElem <;>
        simp [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes]
  rw [hs, hs, this]

theorem nextState_local_node {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)) :
    (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
      (.local_ dest ctx l)).nodes[dest]!.get! =
    (ClientImplementation.handleHelper codec st.nodes[dest]!.get!
      { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed
          (if dest ∈ st.sched.donet then st.sched.donet.get! dest
            else 0)).atNodes
          st.nodes[dest]!.get!.params.dir,
        env := ∅, ctx := ctx, evt :=
          EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).1 := by
  rw [nextState_local crypto (addr := addr) _ st dest ctx l hok]
  simp only [getElem!_set_eq, hok.1, and_self, ↓reduceIte, Option.get!_some]
  rfl

theorem handleHelper_newsend {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (node : ClientImplementation.Node) (ctx : ClientAPI.Context) (evt : Event)
    (hp : NodeNamed crypto addr honest node) :
    let r := ClientImplementation.handleHelper codec node
      { sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes
          node.params.dir, env := ∅, ctx :=
          ctx, evt := evt }
    node.sendreqval.isSome = false → r.1.sendreqval.isSome = true →
      ∃ tx ∈ r.2, tx.msg = codec.enc (.request r.1.sendreqval.get!) ∧
        tx.sigs = [tx.msg] := by
  intro r hn hs
  rcases handleHelper_cases crypto (addr := addr) codec honest signed time node ctx evt hp with
    ⟨_, h, -⟩
        | ⟨_, val, -, -, -, -, h⟩ | ⟨_, oval, -, -, -, h⟩ | ⟨_, -, hs', -, -, h⟩ |
    ⟨_, -, hs', -, h⟩
        | ⟨_, _, _, -, -, -, -, h⟩ | ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, h⟩ <;>
    simp only [r, h] at hs ⊢
  all_goals try (rw [hn] at hs; exact absurd hs Bool.false_ne_true)
  exact ⟨_, Finset.mem_singleton_self _, rfl, rfl⟩

theorem reachable_invar {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) :
    Invar crypto addr codec cparams
      (EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
          tr) := by
  have hNI' := reachable_nodesInvar crypto (addr := addr) codec cparams st tr h1 h2
  have hCPR' :=
      reachable_invar_clientPendingRequests crypto (addr := addr) codec cparams st tr h1 h2
  have hCVE' :=
      reachable_invar_clientValidEnvelopes crypto (addr := addr) codec cparams st tr h1 h2
  have hseq := seqHonest_next (addr := addr) crypto codec st tr
  have hstab' :=
      nextState_stable (addr := addr) crypto (ClientImplementation.program.handle codec) st tr
  simp only [Invar, InvarHelper] at h2
  obtain ⟨hsm, hNI, hSVE, hSPR, hstab, hcl⟩ := h2
  obtain ⟨hlen, -, hsomeEq, hsig⟩ := nextState_basic crypto (addr := addr) codec st tr
  have hpar := interpretParams_next (addr := addr) crypto codec st tr
  have hnew := nextState_new (addr := addr) crypto codec st tr
  have hkeep := nextState_keep (addr := addr) crypto codec st tr
  have htime :=
      nextState_time (addr := addr) crypto (ClientImplementation.program.handle codec) st tr
  have hcases := client_nextState_cases (addr := addr) crypto codec st tr
  simp only [Invar, InvarHelper]
  simp only at hlen hsomeEq hsig hpar hnew hkeep hCPR' hCVE' hcases ⊢
  rw [hseq, hpar]
  generalize hst' :
    EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st tr
    = st' at hlen hsomeEq hsig hpar hnew hkeep hCPR' hCVE' hNI'
              hstab' htime hcases ⊢
  rw [hpar] at hCPR' hCVE'
  rw [hlen]
  refine ⟨hsm, hNI', ?_, ?_, ?_, ?_⟩
  ·
    intro env ⟨he, hsrc, hs⟩
    rw [hlen] at hsrc
    have hs0 : st.nodes[env.src]!.isSome = true := by rw [← hsomeEq]; exact hs
    rcases hnew.2 env
        he with hold | ⟨dest, ctx, l, rfl, hok, tx, htx, i, hi, rfl⟩
    · obtain ⟨hdec, hmatch⟩ := hSVE env ⟨hold, hsrc, hs0⟩
      refine ⟨hdec, ?_⟩
      revert hmatch
      rcases codec.dec
          env.msg with _ | ⟨v⟩ | ⟨s, r⟩ | ⟨o⟩ <;> simp only [imp_self]
      rintro ⟨hrs, henc⟩
      rw [(hkeep _).2.1 hrs]
      exact ⟨hrs, henc⟩
    · simp only at hsrc hs0 ⊢
      have hn := nextState_local_node (addr := addr) crypto codec st dest ctx l hok
      rw [hst'] at hn
      rw [hn]
      rcases handleHelper_tx crypto (addr := addr) codec _ _ _ _ ctx _
          (hNI _ ⟨hok.1, hok.2.1⟩).named tx htx with
        ⟨val, hmsg, hsigs, -⟩ | ⟨oval, -, -, hsigs, hval⟩
      · have hi0 : i = 0 := by rw [hsigs] at hi; simpa using hi
        subst hi0
        simp only [hsigs, hmsg, List.getElem!_cons_zero, dec_enc codec h1,
          Option.isSome_some, true_and]
      · have hi0 : i = 0 := by rw [hsigs] at hi; simpa using hi
        subst hi0
        simp only [hsigs, List.getElem!_cons_zero, dec_enc codec h1,
          Option.isSome_some, hval, Option.get!_some, and_self]
  ·
    intro mevt ⟨hm, hsrc, hs⟩
    rw [hlen] at hsrc
    have hs0 : st.nodes[mevt.src]!.isSome = true := by rw [← hsomeEq]; exact hs
    rcases hnew.1 mevt hm with hold |
      ⟨dest, ctx, l, rfl, hok, -, tx, htx, _, -, rfl⟩
    · obtain ⟨hdec, hmatch⟩ := hSPR mevt ⟨hold, hsrc, hs0⟩
      refine ⟨hdec, ?_⟩
      revert hmatch
      rcases codec.dec
          mevt.msg with _ | ⟨v⟩ | ⟨s, r⟩ | ⟨o⟩ <;> simp only [imp_self]
      rintro ⟨a, b, c, d, e, f, g⟩
      exact ⟨a, b, c, d, e, hsig f, g.trans htime.1⟩
    · simp only at hsrc hs0 ⊢
      have hseal := nextState_sealed (addr := addr) crypto codec st dest ctx l hok tx htx
      rw [hst'] at hseal
      have hid : st.nodes[dest]!.get!.params.id = dest :=
          (hNI dest ⟨hsrc, hs0⟩).2.2.2.1
      rcases handleHelper_tx crypto (addr := addr) codec _ _ _ _ ctx _
          (hNI _ ⟨hok.1, hok.2.1⟩).named tx htx with
        ⟨val, hmsg, hsigs, -⟩ | ⟨oval, -, hmsg, hsigs, -⟩
      · simp only [hmsg, dec_enc codec h1, Option.isSome_some, true_and]
      · simp only [hmsg, dec_enc codec h1, Option.isSome_some,
            true_and, hid, hsigs]
        refine ⟨?_, htime.1⟩
        have := hseal.1 0 (by simp [hsigs])
        simpa [hsigs] using this
  · intro hns
    have hns0 : ¬ st.sched.stable = true := fun h => hns (hstab' h)
    have h0 := hstab hns0
    rw [Finset.card_eq_zero] at h0 ⊢
    apply Finset.eq_empty_of_forall_notMem
    intro mevt hm
    rcases hnew.1 mevt hm with hold | ⟨_, _, _, _, _, hs, -⟩
    · rw [h0] at hold; simp at hold
    · exact hns0 hs
  · rintro ⟨hc, hs⟩
    have hc' : (interpretParams st.nodes).client <
        st'.nodes.length := by rw [hlen]; exact hc
    have hs0 : st.nodes[(interpretParams st.nodes).client]!.isSome = true := by
      rw [← hsomeEq]; exact hs
    refine ⟨?_, hCVE' ⟨hc', hs⟩, hCPR' ⟨hc', hs⟩⟩
    obtain ⟨hold, -, -⟩ := hcl ⟨hc, hs0⟩
    intro hsend
    by_cases hs1 :
        st.nodes[(interpretParams st.nodes).client]!.get!.sendreqval.isSome =
        true
    · rw [(hkeep _).1 hs1]
      exact hsig (hold hs1)
    · have hs1' :
          st.nodes[(interpretParams st.nodes).client]!.get!.sendreqval.isSome =
          false := by simpa using hs1
      rcases hcases with ⟨hn, -, -⟩ | ⟨dest, ctx, l, rfl, hok, h⟩
      · rw [hn] at hsend; exact absurd hsend hs1
      · by_cases hd : dest = (interpretParams st.nodes).client
        · subst hd
          have hn : st'.nodes[(interpretParams st.nodes).client]!.get! =
              (ClientImplementation.handleHelper codec
                st.nodes[(interpretParams st.nodes).client]!.get!
                { sys := (EnumeratedNetwork.procedures crypto
                    (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
                    (if (interpretParams st.nodes).client ∈ st.sched.donet then
                      st.sched.donet.get!
                          (interpretParams st.nodes).client else 0)).atNodes
                    st.nodes[(interpretParams
                        st.nodes).client]!.get!.params.dir,
                  env := ∅, ctx := ctx,
                  evt := EnumeratedNetwork.transitionEvent crypto
                    (.local_ (interpretParams st.nodes).client ctx l) }).1 := by
            rw [h]
            simp only [getElem!_set_eq, hc, and_self, ↓reduceIte,
                Option.get!_some]
          rw [hn] at hsend ⊢
          obtain ⟨tx, htx, hmsg, hsigs⟩ :=
              handleHelper_newsend crypto (addr := addr) codec _ _ _ _ ctx _
                  (hNI _ ⟨hok.1, hok.2.1⟩).named hs1' hsend
          have := (nextState_sealed (addr := addr) crypto codec st _ ctx l hok tx htx).1 0
              (by simp [hsigs])
          rw [hst'] at this
          simpa [hsigs, hmsg] using this
        · have : st'.nodes[(interpretParams st.nodes).client]!.get! =
              st.nodes[(interpretParams st.nodes).client]!.get! := by
            rw [h]; simp only [getElem!_set_eq, hd, false_and, ↓reduceIte]
          rw [this] at hsend; exact absurd hsend hs1

theorem interpretNodes_getElem!
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : ClientNetwork.State) (i : Nat) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]! =
      st.nodes[i]!.map (interpretNodeHelper codec) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_pos st.nodes i hi]
    simp
        only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen, interpretNode]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_neg st.nodes i hi]
    rfl

theorem interpretNodes_nodes (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (s1 s2 : ClientNetwork.State) (h : s1.nodes = s2.nodes) :
    ProofBuilder.interpretNodes interpretNode codec cparams s1 =
      ProofBuilder.interpretNodes interpretNode codec cparams s2 := by
  rcases s1 with ⟨sc1, n1⟩
  rcases s2 with ⟨sc2, n2⟩
  simp only at h
  subst h
  rfl

theorem interpretSend_of_verify {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (h2 : Invar crypto addr codec cparams st) (m : Runtime.Message) (s : Signature)
    (val : ProtocolDefinitions.Value)
    (hc : (interpretParams st.nodes).client < st.nodes.length)
    (hs : st.nodes[(interpretParams st.nodes).client]!.isSome = true)
    (hv : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      (interpretParams st.nodes).client m s () = true)
    (hd : codec.dec m = some (.request val)) :
    interpretSend st.nodes = some val := by
  have hsig : ({ src := (interpretParams st.nodes).client, msg := m } :
      EnumeratedNetwork.Envelope) ∈ st.sched.signed := by
    simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hv
    apply hv.2
    refine ⟨by rw [← EnumeratedNetwork.honestNodes_spec]; exact hc, ?_⟩
    rw [ProofBuilder.network_honestNodes_eq_map, getElem!_pos _ _
      (by simpa using hc), List.getElem_map, ← getElem!_pos st.nodes _ hc]
    exact hs
  simp only [Invar, InvarHelper] at h2
  obtain ⟨-, hcve, -⟩ := h2.2.2.2.2.2 ⟨hc, hs⟩
  have := hcve _ ⟨hsig, rfl⟩
  simp only [hd] at this
  obtain ⟨-, -, -, h⟩ := this
  simp only [interpretSend, hc, hs, and_self, ↓reduceIte]
  exact h

theorem node_next_local {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractClient.ExtraTransition Private)
    (h2 : Invar crypto addr codec cparams st)
    (hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let atr : AbstractNetwork.Transition ClientAPI.Context Nonce
        (AbstractClient.ExtraTransition Private) :=
          { base := .local_ dest ctx l, abs := abs }
    interpretNodeHelper codec
      (ClientImplementation.handleHelper codec st.nodes[dest]!.get!
      { sys := (EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed
          (if dest ∈ st.sched.donet then st.sched.donet.get! dest
            else 0)).atNodes
          st.nodes[dest]!.get!.params.dir,
        env := ∅, ctx := ctx, evt :=
          EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).1 =
    AbstractClient.nextNodeLocal (privateCall crypto codec) crypto codec
      (AbstractClient.proxy (privateCall crypto codec) crypto ast) atr
      (interpretNodeHelper codec st.nodes[dest]!.get!) := by
  intro ast atr
  generalize (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) =
      T0
  rcases l with _ | etime | ⟨created, src, msg, presigs⟩
  ·
    simp only [AbstractClient.nextNodeLocal, atr, EnumeratedNetwork.transitionEvent,
      AbstractClient.RequestReceiveOk, and_false, ↓reduceIte,
        AbstractClient.ResponseSendOk,
      ClientImplementation.handleHelper, interpretNodeHelper]
    obtain ⟨c, hc⟩ : ∃ c, ctx.interrupt () = c := ⟨_, rfl⟩
    cases c with
    | sendRequest val =>
      simp only [hc]
      split_ifs <;> simp
    | sendResponse oval =>
      simp only [hc]
      split_ifs <;> simp_all
    | noop => simp [hc]
  · simp only [AbstractClient.nextNodeLocal, atr, EnumeratedNetwork.transitionEvent,
      AbstractClient.RequestReceiveOk, and_false, ↓reduceIte,
        AbstractClient.ResponseSendOk,
      ClientImplementation.handleHelper, interpretNodeHelper]
    split_ifs <;> simp
  · simp only [AbstractClient.nextNodeLocal, atr, EnumeratedNetwork.transitionEvent,
      AbstractClient.ResponseSendOk, ↓reduceIte]
    set sigs := EnumeratedNetwork.signMessages crypto presigs src with hsigs
    have hdest : dest < st.nodes.length := hok.1
    have hsome : st.nodes[dest]!.isSome = true := hok.2.1
    have hcl : st.nodes[dest]!.get!.params.client =
        (interpretParams st.nodes).client := by
      have := h2; simp only [Invar, InvarHelper] at this
      exact (this.2.1 dest ⟨hdest, hsome⟩).1
    have hnm : NodeNamed crypto addr (EnumeratedNetwork.honestNodes st.nodes)
        st.nodes[dest]!.get! := by
      have := h2; simp only [Invar, InvarHelper] at this
      exact (this.2.1 dest ⟨hdest, hsome⟩).named
    have hncl : st.nodes[dest]!.get!.params.client <
        (EnumeratedNetwork.honestNodes st.nodes).length := hnm.2.1 ▸ hnm.2.2.2
    set node := st.nodes[dest]!.get! with hnode
    have hreq : ∀ val, codec.dec msg = some (.request val) → sigs.length = 1 →
        node.recvreq = none →
        EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
          node.params.client msg sigs[0]! () = true →
        (privateCall crypto codec).request
          (AbstractClient.proxy (privateCall crypto codec) crypto
              ast).extra.priv dest msg sigs =
          some (val, RuntimeLibrary.packPair msg sigs[0]!) := by
      intro val hd hl hr hv
      simp only [privateCall, validateRequest, AbstractClient.proxy, ast,
        ProofBuilder.interpretStateExtra, interpretExtra,
          CheckRequest, hdest, hsome,
        true_and, ← hnode, ClientImplementation.checkSendableMessage,
        ClientImplementation.checkSendableMessageHelper, hr,
          Option.isNone_none, hl,
        decide_true, Bool.and_self, ↓reduceIte, hd,
          ClientImplementation.doCheckSendableMessage,
        EnumeratedNetwork.nodeVerify_of_lt crypto _ _ hncl, hv, Option.isSome_some]
    have hRRO : AbstractClient.RequestReceiveOk codec (privateCall crypto codec)
        (AbstractClient.proxy (privateCall crypto codec) crypto ast) dest
          (.message msg sigs)
        (interpretNodeHelper codec node) ↔
        node.recvreq = none ∧ ∃ val, codec.dec msg = some (.request val) ∧
          sigs.length = 1 ∧
          EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
            node.params.client msg sigs[0]! () = true := by
      constructor
      · rintro ⟨hr, -, hq, -⟩
        simp only [interpretNodeHelper, Option.isNone_iff_eq_none] at hr
        refine ⟨hr, ?_⟩
        by_contra hne
        simp only [privateCall, validateRequest, AbstractClient.proxy, ast,
          ProofBuilder.interpretStateExtra, interpretExtra, CheckRequest,
          ClientImplementation.checkSendableMessage,
          ClientImplementation.checkSendableMessageHelper, ← hnode, hr,
            Option.isNone_none,
          Bool.true_and, hdest, hsome, true_and] at hq
        rcases hd : codec.dec msg with _ | ⟨val⟩ | ⟨s1, r1⟩ | ⟨o1⟩ <;>
          simp only [hd] at hq <;> split_ifs at hq with hc <;>
          (try simp only [Option.isSome_none, Bool.false_eq_true] at hq)
        all_goals rename_i hdo
        · simp only [ClientImplementation.doCheckSendableMessage,
            EnumeratedNetwork.nodeVerify_of_lt crypto _ _ hncl] at hdo
          split_ifs at hdo with hv
          · exact hne ⟨val, hd, by simpa using hc, hv⟩
          · simp at hdo
        · simp [RuntimeLibrary.futureNone] at hdo
      · rintro ⟨hr, val, hd, hl, hv⟩
        have hq := hreq val hd hl hr hv
        simp only [AbstractClient.RequestReceiveOk, interpretNodeHelper, hr,
          Option.isNone_none,
          hd, Option.isSome_some, true_and, hq, Option.get!_some]
        refine ⟨?_, fun hok' => ?_⟩
        · simp only [privateCall, unseal_, SpecLibrary.unpack_pack, hd,
            AbstractClient.proxy, ast,
            ProofBuilder.interpretStateExtra, interpretExtra, ← hcl,
              hv, ↓reduceIte]
        · simp only [AbstractClient.proxy_old, ast,
            ProofBuilder.interpretStateExtra,
            interpretExtra, Bool.and_eq_true, decide_eq_true_eq] at hok' ⊢
          have hc : (interpretParams st.nodes).client < st.nodes.length := by
            simpa [ProofBuilder.interpretNodes] using hok'.1
          have hs :
              st.nodes[(interpretParams st.nodes).client]!.isSome = true := by
            have := hok'.2
            rw [interpretNodes_getElem!] at this
            simpa using this
          rw [interpretSend_of_verify crypto (addr := addr) codec cparams st h2 msg
            sigs[0]! val hc hs (hcl ▸ hv) hd]
          simp
    by_cases hR :
        AbstractClient.RequestReceiveOk codec (privateCall crypto codec)
        (AbstractClient.proxy (privateCall crypto codec) crypto ast) dest
          (.message msg sigs)
        (interpretNodeHelper codec node)
    · obtain ⟨hr, val, hd, hl, hv⟩ := hRRO.1 hR
      simp only [hR, ↓reduceIte, hreq val hd hl hr hv]
      rw [hnm.procedures]
      simp
        only [interpretNodeHelper, ClientImplementation.handleHelper, hd, ne_eq,
        hl,
        not_true_eq_false, ↓reduceIte, EnumeratedNetwork.nodeProcedures,
        EnumeratedNetwork.nodeVerify_of_lt crypto _ _ hncl, hv, Bool.not_true,
        Bool.false_eq_true, hr, Option.isSome_none]
    · simp only [hR, ↓reduceIte]
      rcases handleHelper_cases crypto (addr := addr) codec (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed T0 node ctx (.message msg sigs) hnm with
        ⟨_, h, -⟩ | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, he, -⟩ |
        ⟨emsg, esigs, val, he, hd, hl, hv, h⟩
            | ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, h⟩
      · rw [h]; rfl
      · cases he
      · cases he
      · cases he
      · cases he
      · simp only [Runtime.Event.message.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [h]
        by_cases hr : node.recvreq.isSome = true
        · simp only [hr, ↓reduceIte]
        · exact absurd (hRRO.2 ⟨by simpa using hr, val, hd, hl, hv⟩) hR
      · rw [h]; rfl

theorem reachable_node_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : EnumeratedNetwork.State ClientImplementation.Node)
    (tr : EnumeratedNetwork.Transition ClientAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition ClientAPI.Context Nonce
        (AbstractClient.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' :=
        EnumeratedNetwork.nextState crypto addr (ClientImplementation.program.handle codec) st
        tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    ast'.nodes = (ProofBuilder.next AbstractClient.TickOk
        (AbstractClient.nextBase (privateCall crypto codec) crypto codec)
        (AbstractClient.nextNode (privateCall crypto codec) crypto codec) ast
          atr).nodes := by
  intro ast ftr atr st' ast'
  obtain ⟨hlen, -, hsomeEq, -⟩ := nextState_basic crypto (addr := addr) codec st tr
  rcases tr with g | ⟨dest, ctx, l⟩
  ·
    have hn : st'.nodes = st.nodes := by
      rcases client_nextState_cases crypto (addr := addr) codec st
          (.global g) with ⟨h, -, -⟩ | ⟨_, _, _, h, -⟩
      · exact h
      · cases h
    have hl : ast'.nodes = ast.nodes :=
      interpretNodes_nodes codec cparams st' st hn
    rw [hl]
    have hf : ∃ g', atr.base = .global g' := by
      simp only [atr, ftr, NetworkAbstraction.filterTransition]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨g', hg'⟩ := hf
    simp only [ProofBuilder.next, hg']
    split_ifs <;> cases g' <;> rfl
  · have hf : atr.base = .local_ dest ctx l := by
      simp only [atr, ftr, NetworkAbstraction.filterTransition]
      split
      · rename_i h; exact absurd h.2 (by simp)
      · rfl
    simp only [ProofBuilder.next, hf]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    apply List.ext_getElem
    · simp [ast', ast, ProofBuilder.interpretStateExtra,
        ProofBuilder.interpretNodes, ProofBuilder.nextNodes, st', hlen]
    · intro i hi1 hi2
      have hi : i < st.nodes.length := by
        simpa [ast', ProofBuilder.interpretStateExtra,
          ProofBuilder.interpretNodes, st', hlen] using hi1
      rw [← getElem!_pos _ i hi1]
      simp only [ast', ProofBuilder.interpretStateExtra,
          interpretNodes_getElem!]
      simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
      rw [← getElem!_pos _ i (by simpa [ast, ProofBuilder.interpretStateExtra,
        ProofBuilder.interpretNodes] using hi)]
      simp only [ast, ProofBuilder.interpretStateExtra, interpretNodes_getElem!]
      have hsi := hsomeEq i
      rcases hn : st.nodes[i]! with _ | node
      · rw [hn] at hsi
        cases hn' : st'.nodes[i]! with
        | none => rfl
        | some _ => rw [hn'] at hsi; simp at hsi
      · rw [hn] at hsi
        obtain ⟨node', hn'⟩ : ∃ node', st'.nodes[i]! = some node' := by
          cases hn' : st'.nodes[i]! with
          | none => rw [hn'] at hsi; simp at hsi
          | some n' => exact ⟨n', rfl⟩
        rw [hn']
        simp only [Option.map_some, Option.some.injEq]
        simp only [AbstractClient.nextNode, hf]
        by_cases hid : i = dest
        · subst hid
          simp only [↓reduceIte]
          have hnode : st.nodes[i]!.get! = node := by rw [hn]; rfl
          by_cases hok : EnumeratedNetwork.TransitionOk st (.local_ i ctx l)
          · have h' := nextState_local_node crypto (addr := addr) codec st i ctx l hok
            have hn'' : (EnumeratedNetwork.nextState crypto
                addr (ClientImplementation.program.handle codec) st
                (.local_ i ctx l)).nodes[i]! = some node' := hn'
            rw [hn'', Option.get!_some, hnode] at h'
            rw [h']
            have := node_next_local crypto (addr := addr) codec cparams st i ctx l
              (interpretTransition crypto addr codec cparams st (.local_ i ctx l)) h2
                hok
            simp only [hnode] at this
            rw [this]
            have hft :
                NetworkAbstraction.filterTransition st (.local_ i ctx l) =
                .local_ i ctx l := by simp [NetworkAbstraction.filterTransition]
            simp only [atr, ftr, hft]
            rfl
          · have hst : st'.nodes = st.nodes := by
              rcases client_nextState_cases crypto (addr := addr) codec st
                  (.local_ i ctx l) with
                ⟨h, -, -⟩ | ⟨_, _, _, h, hok', -⟩
              · exact h
              · simp only [EnumeratedNetwork.Transition.local_.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                exact absurd hok' hok
            rw [hst, hn] at hn'
            cases hn'
            have hl : ∃ etime, l = .timeout etime := by
              rcases l with _ | etime | _
              · exact absurd ⟨hi, by rw [hn]; rfl, trivial⟩ hok
              · exact ⟨etime, rfl⟩
              · exact absurd ⟨hi, by rw [hn]; rfl, trivial⟩ hok
            obtain ⟨etime, rfl⟩ := hl
            simp
              only [AbstractClient.nextNodeLocal, hf, EnumeratedNetwork.transitionEvent,
              AbstractClient.RequestReceiveOk, and_false, ↓reduceIte,
              AbstractClient.ResponseSendOk]
        · simp only [hid, ↓reduceIte]
          have : st'.nodes[i]! = st.nodes[i]! := by
            rcases client_nextState_cases crypto (addr := addr) codec st
                (.local_ dest ctx l) with
              ⟨h, -, -⟩ | ⟨_, _, _, h, -, h'⟩
            · simp only [st', h]
            · simp only [EnumeratedNetwork.Transition.local_.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp only [st', h', getElem!_set_eq, Ne.symm hid,
                  false_and, ↓reduceIte]
          rw [this, hn] at hn'
          cases hn'
          rfl

end ClientRemoveNetwork
