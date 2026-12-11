import Framework.Std.Program.ProgramBuilder
import Framework.Std.Program.JoinProgram2Sum
import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.ClientValueCodec
import Lib4.Pbft3.ExecutionLedger
import Lib4.Pbft3.ReplicatedLogServiceImplementation
import Lib4H.HotStuff.Block
import Lib4H.HotStuff.ChainAPI
import Lib4H.HotStuff.ChainStateAPI
import Lib4H.HotStuff.RClientsAPI
import Lib4H.HotStuff.RClientsImplementation

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof Value ValueCertificate)

namespace HotStuffLogServiceImplementation

abbrev ImplParameters := ReplicatedLogServiceImplementation.ImplParameters

abbrev Parameters3 :=
  (ChainAPI.Parameters × ChainStateAPI.Parameters) × RClientsAPI.Parameters

abbrev Query3 :=
  JoinProgram2Sum.X2 (JoinProgram2Sum.X2 ChainAPI.Query ChainStateAPI.Query)
    RClientsAPI.Query

abbrev Context3 :=
  JoinProgram2Sum.X2 (JoinProgram2Sum.X2 ChainAPI.Context ChainStateAPI.Context)
    RClientsAPI.Context

abbrev Message3 (M CS CL : Type) :=
  JoinProgram2Sum.U2 (JoinProgram2Sum.U2 (View × M) CS) CL

def keyOf (v : ViewValue) : Option RClientsAPI.Key :=
  v.map fun x => ClientValueCodec.keyOf (ClientValueCodec.decode x)

def higher (a b : Option (ValueCertificate × ViewValue)) :
    Option (ValueCertificate × ViewValue) :=
  match a, b with
  | none, _ => b
  | some _, none => a
  | some (x, _), some (y, _) => if y.view > x.view then b else a

def below (w : View) (c : Option (ValueCertificate × ViewValue)) :
    Option (ValueCertificate × ViewValue) :=
  c.filter fun (x, _) => decide (x.view < w)

def certOf (c : Option (View × ValueCertificate × ViewValue)) :
    Option (ValueCertificate × ViewValue) :=
  c.map fun (_, cert, val) => (cert, val)

def blockOn (highQC : Option (ValueCertificate × ViewValue))
    (proof : ViewProof) : Option HotStuffBlock.Block :=
  match highQC with
  | none => some { parentView := none, height := 0, request := some proof }
  | some (c, val) =>
    (HotStuffBlock.blockOfValue val).map fun parent =>
      { parentView := some c.view, height := parent.height + 1,
        request := some proof }

def takesEffect {M CS CL : Type} (codec : Codec.Bytes (Message3 M CS CL))
    (evt : Event) (pview : View) (reported : Bool) : Bool :=
  match evt with
  | .interrupt => true
  | .timeout _ => false
  | .message msg _ =>
    match codec.dec msg with
    | some (.first (.first (v, _))) => v != pview || reported
    | _ => true

def enteredPayload (ch : ChainAPI.Query)
    (fromCommit fromVC fromEnter : Option (View × ViewProof)) (nowVC :
      Option (View × ViewProof × Option (ValueCertificate × ViewValue))) :
    Option (ValueCertificate × ViewValue) :=
  match fromCommit, fromVC, fromEnter with
  | some _, _, _ => none
  | none, some _, _ => nowVC.bind fun (_, _, payload) => payload
  | none, none, some (w, proof) =>
    match HotStuffBlock.decodeEntry proof with
    | some (.viewChange vc) =>
      if w = 0 then none else (ch.highQCOf (w-1) vc ()).bind id
    | some (.commit c) => (ch.checkCertificate c ()).map fun val => (c, val)
    | _ => none
  | none, none, none => none

def enteredCert (committed : Option (View × ValueCertificate × ViewValue))
    (fromEnter : Option (View × ViewProof)) : Option ValueCertificate :=
  match committed, fromEnter with
  | none, some (_, proof) =>
    match HotStuffBlock.decodeEntry proof with
    | some (.commit c) => some c
    | _ => none
  | _, _ => none

def commitCheck (ch : ChainAPI.Query) (cert : ValueCertificate) :
    RuntimeLibrary.FutureOption ViewValue :=
  fun () =>
    if ch.checkEntry (cert.view + 1) (HotStuffBlock.entryCommit cert) () then
      ch.checkCertificate cert ()
    else
      none

def run (evt : Event) : Bool :=
  match evt with
  | .message .. => true
  | _ => false

def expected (wf : Runtime.Message → Bool) (cl : RClientsAPI.Query) (run : Bool)
    (d : ExecutionLedger.Decision) : RClientsAPI.ExpectedQ :=
  if run then cl.expectedAfter wf d else cl.expected

def frontier (wf : Runtime.Message → Bool) (cl : RClientsAPI.Query) (run : Bool)
    (d : ExecutionLedger.Decision) : ProtocolDefinitions.SeqNum :=
  if run then cl.progressAfter wf d else cl.progress ()

def wrapCheck (wf : Runtime.Message → Bool)
    (chk : ReplicatedLogServiceAPI.CheckQ) (q : ViewProof) :
    RuntimeLibrary.FutureOption Value :=
  fun () =>
    match RClientsImplementation.unpackRequest q with
    | some (p, v) =>
      if decide (chk p () = some v) && wf (ClientValueCodec.decode v).pay then
        some v
      else none
    | none => none

structure Readings where
  chainReads : ChainAPI.Reads
  committed : Option (View × ValueCertificate × ViewValue)
  prepared : Option (View × ValueCertificate × ViewValue)
  precommitted : Option (View × ValueCertificate × ViewValue)
  nowVC : Option (View × ViewProof × Option (ValueCertificate × ViewValue))
  nowEnter : Option (View × ViewProof)
  chainProposal :
    Option (View × HotStuffBlock.Block × Option (ValueCertificate × ViewValue))
  entered : Option (View × ViewProof)
  enteredQC : Option (ValueCertificate × ViewValue)
  enteredCommit : Option ValueCertificate
  proposalQC : Option (ValueCertificate × ViewValue)
  pview : View
  pentry : Option ViewProof
  highQC : Option (ValueCertificate × ViewValue)
  proposal :
    Option (View × HotStuffBlock.Block × Option ValueCertificate × ViewProof ×
      RClientsAPI.Key)
  decision : ExecutionLedger.Decision
  decisionKey : Option RClientsAPI.Key
  run : Bool
  expected : RClientsAPI.ExpectedQ

def readings {M CS CL : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message3 M CS CL)) (evt : Event) (qy : Query3)
    (chk : ReplicatedLogServiceAPI.CheckQ) : Readings :=
  let ch := qy.first.first
  let cs := qy.first.second
  let cl := qy.second
  let cv := cs.curView ()
  let chainReads : ChainAPI.Reads :=
    { curView := cs.curView, entryProof := cs.entryProof,
      lockedQC := cs.lockedQC, prepareQC := cs.prepareQC,
      checkRequest := wrapCheck wf chk,
      heldRequest := fun () => cl.holds cv,
      failures := cs.failures }
  let committed := ch.nowCommit chainReads
  let prepared := ch.nowPrepare chainReads
  let precommitted := ch.nowPrecommit chainReads
  let nowVC := ch.nowViewChangeCertificate chainReads
  let nowEnter := ch.nowEnterView chainReads
  let chainProposal := ch.nowProposal chainReads
  let above := fun (e : View × ViewProof) => decide (e.1 > cv)
  let fromCommit :=
    (committed.map fun (v, c, _) => (v + 1, HotStuffBlock.entryCommit c))
      |>.filter above
  let fromVC :=
    (nowVC.map fun (v, p, _) => (v + 1, HotStuffBlock.entryViewChange p))
      |>.filter above
  let fromEnter := nowEnter.filter above
  let entered := fromCommit <|> fromVC <|> fromEnter
  let enteredQC := enteredPayload ch fromCommit fromVC fromEnter nowVC
  let proposalQC := chainProposal.bind fun (_, _, qc) => qc
  let pview := match entered with
    | some (v, _) => v
    | none => cv
  let pentry := match entered with
    | some (_, p) => some p
    | none => cs.entryProof pview
  let highQC :=
    higher (higher (higher (higher (below pview (cs.prepareQC ()))
      (below pview (certOf prepared))) (below pview (certOf precommitted)))
      (below pview (certOf committed))) (below pview enteredQC)
  let decision : ExecutionLedger.Decision :=
    if run evt then
      (cs.nowDecided committed).map fun (h, b) =>
        (h, HotStuffBlock.valueOf b cl.requestValue)
    else none
  let decisionKey := decision.bind fun (_, v) => keyOf v
  let exp := expected wf cl (run evt) decision
  let proposal :=
    match pentry with
    | none => none
    | some entry =>
      if cl.leads pview && cl.proposedIn () != some pview then
        match cl.heldRequest pview exp with
        | some (val, proof, key) =>
          (blockOn highQC (RClientsImplementation.packRequest proof val)).bind
            fun b =>
              if b.height ≥ frontier wf cl (run evt) decision then
                some (pview, b, highQC.map Prod.fst, entry, key)
              else none
        | none => none
      else none
  { chainReads := chainReads, committed := committed, prepared := prepared,
    precommitted := precommitted, nowVC := nowVC, nowEnter := nowEnter,
    chainProposal := chainProposal, entered := entered,
    enteredQC := enteredQC, enteredCommit := enteredCert committed nowEnter,
    proposalQC := proposalQC, pview := pview,
    pentry := pentry, highQC := highQC, proposal := proposal,
    decision := decision, decisionKey := decisionKey, run := run evt,
    expected := exp }

def chainInterrupt (r : Readings) : ChainAPI.InterruptR :=
  match r.proposal with
  | some (v, b, qc, entry, _) => .propose v b qc entry
  | none =>
    match r.pentry with
    | some entry => .wake r.pview entry
    | none => .noop

def incoming (evt : Event) (ctx : ReplicatedLogServiceAPI.Context) :
    Unit → Option CoreAPI.Candidate :=
  match evt with
  | .interrupt => ctx.incoming
  | _ => fun _ => none

def context {M CS CL : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message3 M CS CL)) (evt : Event) (qy : Query3)
    (ctx : ReplicatedLogServiceAPI.Context) : Context3 :=
  let ch := qy.first.first
  let cs := qy.first.second
  let r := readings wf codec evt qy ctx.checkRequest
  let intr := chainInterrupt r
  let d := r.decision
  { first :=
      { first := { r.chainReads with interrupt := fun () => intr },
        second :=
          { entered := fun () => r.entered,
            prepared := fun () => r.prepared,
            precommitted := fun () => r.precommitted,
            committed := fun () => r.committed,
            proposalQC := fun () => r.proposalQC,
            enteredQC := fun () => r.enteredQC,
            checkCertificate := ch.checkCertificate,
            checkCommit := commitCheck ch,
            enteredCommit := fun () => r.enteredCommit,
            runs := fun () => r.run } },
    second :=
      { incoming := incoming evt ctx,
        readRequest := ctx.readRequest,
        wellformed := wf,
        decided := fun () => d.map fun (h, _) => (h, r.decisionKey),
        proposed := fun () =>
          if takesEffect codec evt r.pview r.nowEnter.isSome then
            r.proposal.map fun (v, _, _, _, key) => (v, some key)
          else none,
        entered := fun () => r.entered.map Prod.fst,
        curView := cs.curView,
        record := fun () => d,
        run := fun () => r.run,
        snapshot := ctx.snapshot } }

def interface {M CS CL : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message3 M CS CL)) (evt : Event) (qy : Query3) :
    ReplicatedLogServiceAPI.Query :=
  let cl := qy.second
  { delivered := fun chk =>
      if run evt then cl.delivered wf (readings wf codec evt qy chk).decision
      else [],
    install := fun _ => none,
    epoch := fun () =>
      (readings wf codec evt qy (fun _ => RuntimeLibrary.futureNone)).pview }

def pp0 : ImplParameters :=
  ReplicatedLogServiceImplementation.pp0

def leaderClamp (params : ImplParameters) : NodeID :=
  if params.priv.leader < params.dir.size then params.priv.leader else 0

def pp (params : ImplParameters) : Parameters3 :=
  let chain : ChainAPI.Parameters :=
    { leader0 := leaderClamp params, duration0 := params.priv.vduration,
      dir := params.dir, id := params.id }
  let state : ChainStateAPI.Parameters :=
    { duration := params.priv.cduration, dir := params.dir,
      id := params.id }
  let clients : RClientsAPI.Parameters :=
    { toLS := params.toPublicParameters, leader0 := leaderClamp params,
      dir := params.dir, id := params.id }
  ((chain, state), clients)

def edge {M CS CL : Type} (wf : Runtime.Message → Bool) :
    ProgramBuilder.Edge (Message3 M CS CL) Parameters3 ImplParameters
      Context3 Query3 ReplicatedLogServiceAPI.Context
      ReplicatedLogServiceAPI.Query :=
  ⟨pp0, pp, context wf, interface wf⟩

def implParamsOk (dir : Runtime.Directory)
    (params : List (Option ImplParameters)) : Prop :=
  ProofBuilder.Params.UI dir params ∧
    ProofBuilder.Params.Agree ReplicatedLogServiceAPI.Parameters.priv params

local instance chainIds : ProofBuilder.Params.Ids ChainAPI.Parameters :=
  ⟨ChainAPI.Parameters.dir, ChainAPI.Parameters.id⟩

local instance chainStateIds :
    ProofBuilder.Params.Ids ChainStateAPI.Parameters :=
  ⟨ChainStateAPI.Parameters.dir, ChainStateAPI.Parameters.id⟩

theorem pp_ui {dir : Runtime.Directory} {params : List (Option ImplParameters)}
    (h : ProofBuilder.Params.UI dir params) : ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
          (ProofBuilder.Params.UI dir))
      (ProofBuilder.Params.UI dir) (ProofBuilder.mapParams pp params) :=
  ProofBuilder.Params.UI.triple pp (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h

theorem leaderClamp_lt (params : ImplParameters)
    (h : params.id < params.dir.size) :
    leaderClamp params < params.dir.size := by
  unfold leaderClamp
  split
  · assumption
  · exact Nat.zero_lt_of_lt h

end HotStuffLogServiceImplementation
