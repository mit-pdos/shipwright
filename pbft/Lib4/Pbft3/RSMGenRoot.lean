import Lib4.Pbft3.RSMGen
import Lib4.Pbft3.DirWrap
import Framework.Memo
import Framework.Linkaux.QueryShareN
import Framework.Route
import Lib4.Pbft3.UnsealFast

open Runtime (NodeID PublicKey Time Event Signature Verifier)

namespace RSMRootFused

structure ReqUnsealBox where
  fn : LogAPI.UnsealQ

def memoReqUnseal (u : LogAPI.UnsealQ) (msg : ByteArray) (key : Option Nat) :
    ReqUnsealBox :=
  match key with
  | none => { fn := u }
  | some j =>
    let k := Thunk.mk (fun () => msg.extract j msg.size)
    let t := Thunk.mk (fun () => u k.get ())
    { fn := fun (pay : ProtocolDefinitions.ViewProof) =>
        if pay.size + j == msg.size && pay == k.get then
          (fun () => t.get)
        else u pay }

theorem memoReqUnseal_fn (u : LogAPI.UnsealQ) (msg : ByteArray)
    (key : Option Nat) : (memoReqUnseal u msg key).fn = u := by
  match key with
  | none => rfl
  | some j =>
    funext pay
    simp only [memoReqUnseal]
    split
    · next h =>
      have hp : pay = msg.extract j msg.size := by
        simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2
      subst hp
      ext u0 : 2
      cases u0
      rfl
    · rfl

def ppRequestAt (msg : ByteArray) : Option Nat :=
  if msg.size > 4 && msg[0]! == 1 && msg[1]! == 0 && msg[2]! == 0 &&
      msg[3]! == 0 then
    let r1 := StreamCodec.decodeNatAt msg 4
    let r2 := StreamCodec.decodeNatAt msg r1.2
    let i := r2.2
    if i + 2 < msg.size && msg[i]! == 0 && msg[i + 1]! == 0 &&
        msg[i + 2]! == 3 then
      let e := StreamCodec.decodeNatAt msg (i + 3)
      let c := StreamCodec.decodeNatAt msg e.2
      let k := c.2 + c.1
      if k < msg.size && msg[k]! == 1 then some (k + 1) else none
    else none
  else none

@[noinline] def stepReqBox (u : LogAPI.UnsealQ) (evt : Event) : ReqUnsealBox :=
  match evt with
  | .message msg _ => memoReqUnseal u msg (ppRequestAt msg)
  | _ => { fn := u }

theorem stepReqBox_fn (u : LogAPI.UnsealQ) (evt : Event) :
    (stepReqBox u evt).fn = u := by
  cases evt <;> simp [stepReqBox, memoReqUnseal_fn]

theorem chkSite {NF E L : Type} (fep : FELeaf NF E L) {M : Type}
    (codec root0 : Codec.Bytes (RSMImplementation.Message2 M))
    (pF : Codec.Bytes FrontendAPI.Message) (hroot : codec = root0)
    (hpF : SumCodec2.codec1 root0 = pF)
    (fchk : NF → ProgramQuery.Input L → ReplicatedLogServiceAPI.CheckQ)
    (hchk : ∀ n i, (fep.iface pF n i).checkRequest = fchk n i) (n : NF)
    (i : ProgramQuery.Input L) :
    (fep.iface (SumCodec2.codec1 codec) n i).checkRequest = fchk n i := by
  subst hroot; subst hpF; exact hchk n i

theorem unsealSite {NF E L : Type} (fep : FELeaf NF E L) {M : Type}
    (codec root0 : Codec.Bytes (RSMImplementation.Message2 M))
    (pF : Codec.Bytes FrontendAPI.Message) (hroot : codec = root0)
    (hpF : SumCodec2.codec1 root0 = pF)
    (fchk : NF → ProgramQuery.Input L → ReplicatedLogServiceAPI.CheckQ)
    (hchk : ∀ n i, (fep.iface pF n i).checkRequest = fchk n i)
    (fus : NF → ProgramQuery.Input L → LogAPI.UnsealQ)
    (hus : ∀ n i, fus n i = ReplicatedLogServiceImplementation.unseal_ (fchk n i))
    (n : NF) (i : ProgramQuery.Input L) (evt : Event) :
    ReplicatedLogServiceImplementation.unseal_
        (fep.iface (SumCodec2.codec1 codec) n i).checkRequest =
      (stepReqBox (fus n i) evt).fn := by
  rw [stepReqBox_fn, hus, chkSite fep codec root0 pF hroot hpF fchk hchk n i]

@[inline]
def childAtK {NL E M L K : Type} (lK : LSLeafK NL E M L K)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (n : NL)
    (sysq : ProgramQuery.Cryptography L) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) (kL : K)
    (qL : ReplicatedLogServiceAPI.QueryJ)
    (qV : ReplicatedLogServiceImplementation.Query3)
    (d : ExecutionLedger.Decision) :
    K × ReplicatedLogServiceAPI.QueryJ × ReplicatedLogServiceImplementation.Query3 ×
      ExecutionLedger.Decision :=
  if sameEvent codec evt then (kL, qL, qV, d)
  else
    let cR := SumCodec2Example.codec2 codec
    let c1 := SumCodec2Example.codec1 cR
    let e1 := ProgramBuilderSum2Example.eventFor cR.dec 1
      (ProgramBuilderSum2Example.eventFor codec.dec 2 evt)
    let k := lK.c.q c1 n { sys := sysq, evt := e1 }
    let q := lK.c.qOf k
    let v := ReplicatedLogServiceImplementation.viewQuery c1 e1 q
    (k, q, v, ReplicatedLogServiceImplementation.stepDecision c1 e1 v chk)

theorem childAtK_eq {NL E M L K : Type} (lK : LSLeafK NL E M L K)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (n : NL)
    (sysq : ProgramQuery.Cryptography L) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    let c1 := SumCodec2Example.codec1 (SumCodec2Example.codec2 codec)
    let e1 := ProgramBuilderSum2Example.eventFor
      (SumCodec2Example.codec2 codec).dec 1
      (ProgramBuilderSum2Example.eventFor codec.dec 2 evt)
    let k0 := lK.c.q c1 n { sys := sysq, evt := evt }
    let k1 := lK.c.q c1 n { sys := sysq, evt := e1 }
    (k1, lK.c.qOf k1,
       ReplicatedLogServiceImplementation.viewQuery c1 e1 (lK.c.qOf k1),
       ReplicatedLogServiceImplementation.stepDecision c1 e1
         (ReplicatedLogServiceImplementation.viewQuery c1 e1 (lK.c.qOf k1)) chk) =
    childAtK lK codec n sysq evt chk k0 (lK.c.qOf k0)
        (ReplicatedLogServiceImplementation.viewQuery c1 evt (lK.c.qOf k0))
        (ReplicatedLogServiceImplementation.stepDecision c1 evt
          (ReplicatedLogServiceImplementation.viewQuery c1 evt (lK.c.qOf k0)) chk) := by
  intro c1 e1 k0 k1
  unfold childAtK
  by_cases h : sameEvent codec evt = true
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    simp only [k1, e1, sameEvent_spec codec evt h]
    rfl
  · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h)]

section Base
variable {NF NL E M L NX Machine Operation Result K : Type}
  (fep : FELeaf NF E L) (lK : LSLeafK NL E M L K)
  (xcp : XCLeaf NX E L Machine Result)
  (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
  (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
  (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
  (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L)

open Memo in
noncomputable def origStepMK :
    ((NF × (NL × NX)) × E) × ReplicationServiceAPI.Query Operation Result :=
  let evt := input.evt
  let sysq : ProgramQuery.Cryptography L :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let sysS := ZeroExtensionProgram.filterSys F input.sys
  let sysqS : ProgramQuery.Cryptography _ :=
    { sign := sysS.sign, verify := sysS.verify, hash := sysS.hash }
  let cF := SumCodec2Example.codec1 codec
  let cR := SumCodec2Example.codec2 codec
  let c1 := SumCodec2Example.codec1 cR
  let c2 := SumCodec2Example.codec2 cR
  let eF := ProgramBuilderSum2Example.eventFor codec.dec 1 evt
  let eR := ProgramBuilderSum2Example.eventFor codec.dec 2 evt
  let e1 := ProgramBuilderSum2Example.eventFor cR.dec 1 eR
  let e2 := ProgramBuilderSum2Example.eventFor cR.dec 2 eR
  let qF := cached (.childQuery [0]) (fep.iface cF node.1 { sys := sysq, evt := evt })
  let kL := cached (.named "childCache")
    (lK.c.q c1 node.2.1 { sys := sysqS, evt := evt })
  let qL := cached (.childQuery [1, 0]) (lK.c.qOf kL)
  let qV := cached (.named "view") (ReplicatedLogServiceImplementation.viewQuery c1 evt qL)
  let qX := cached (.childQuery [1, 1]) (xcp.iface c2 node.2.2 { sys := sysqS, evt := evt })
  let d := cached .decision
    (ReplicatedLogServiceImplementation.stepDecision c1 evt qV qF.checkRequest)
  let q2 : RSMRootFused.Query2F Result :=
    { first := qF, second := { first := lsQuery wf c1 evt qV d, second := qX } }
  let ctxR := RSMRootFused.contextS opcodec codec evt q2 input.ctx
  let rF := fep.handle cF node.1
    { sys := input.sys, env := input.env, ctx := ctxR.first, evt := eF }
  let k1 := lK.c.q c1 node.2.1 { sys := sysqS, evt := e1 }
  let p := cachedP (.named "childAtJoin")
    (childAtK lK codec node.2.1 sysqS evt qF.checkRequest kL qL qV d)
    (k1, lK.c.qOf k1,
      ReplicatedLogServiceImplementation.viewQuery c1 e1 (lK.c.qOf k1),
      ReplicatedLogServiceImplementation.stepDecision c1 e1
        (ReplicatedLogServiceImplementation.viewQuery c1 e1 (lK.c.qOf k1))
        qF.checkRequest)
    (childAtK_eq lK codec node.2.1 sysqS evt qF.checkRequest)
  let ctxL := splitJ c1 e1 p.2.1
    (ReplicatedLogServiceImplementation.contextHelperWith wf c1 e1 p.2.2.1
      ctxR.second.first p.2.2.2)
  let r1 := lK.c.h c1 node.2.1
    { sys := sysS, env := rF.2, ctx := ctxL, evt := e1 } (some p.1)
  let r2 := xcp.handle c2 node.2.2
    { sys := sysS, env := r1.2, ctx := ctxR.second.second, evt := e2 }
  (((rF.1, (r1.1, r2.1)), r2.2), RSMImplementation.interface rcodec codec evt
    ⟨q2.first, some (ReplicaImplementation.interface
      (SumCodec2Example.codec2 codec) evt q2.second)⟩)

theorem origStepMK_eq :
    origStepMK fep lK xcp wf opcodec rcodec F codec node input =
      origStepQ fep lK.leaf xcp wf opcodec rcodec F codec node input := by
  obtain ⟨sys, env, ctx, evt⟩ := input
  simp only [origStepMK, origStepQ, Memo.cached, Memo.cachedP, contextJ_eq,
    lK.ok.iface]
  rw [QueryShare.cached']
  rfl

derive_erased origStepEK from origStepMK

theorem origStepEK_eq :
    origStepEK fep lK xcp wf opcodec rcodec F codec node input =
      origStepQ fep lK.leaf xcp wf opcodec rcodec F codec node input := by
  rw [← origStepEK.eq, origStepMK_eq]

end Base

theorem projSite1 {M1 M2 : Type} (e : Codec.Encoder M1 Codec.BytesT)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (evt : Event)
    (h : e = SumCodec2.encode1 codec.enc) :
    SumCodec2Example.codec1 codec = proj1E e codec evt := by
  subst h; rw [proj1E_eq, proj1_eq]

theorem projSite2 {M1 M2 : Type} (e : Codec.Encoder M2 Codec.BytesT)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (evt : Event)
    (h : e = SumCodec2.encode2 codec.enc) :
    SumCodec2Example.codec2 codec = proj2E e codec evt := by
  subst h; rw [proj2E_eq, proj2_eq]

theorem pinSiteE {X Y E M L K : Type}
    (lK : LSLeafK ((X × RSMCore.Node) × Y) E M L K)
    (hmc : ∀ codec n (inp : ProgramQuery.Input L), ∃
        (c : Codec.Bytes RSMCore.Message),
      (lK.leaf.iface codec n inp).first.second =
        (RSMCore.leaf (Env := E) (LazySig := L)).iface c n.1.2 inp)
    (wf : Runtime.Message → Bool)
    (c1 : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event)
    (n : (X × RSMCore.Node) × Y) (inp : ProgramQuery.Input L)
    (d : ExecutionLedger.Decision) (ev : Event) :
    pin wf (ReplicatedLogServiceImplementation.viewQuery c1 evt
        (lK.c.qOf (lK.c.q c1 n inp))) d =
      pinLedgerR wf (ledgerAt wf n.1.2 d ev)
        (ReplicatedLogServiceImplementation.viewQuery c1 evt
          (lK.c.qOf (lK.c.q c1 n inp))) d := by
  obtain ⟨c, h⟩ := hmc c1 n inp
  rw [← pinLedgerE_R, pinLedgerE_eq (Env := E) (LazySig := L) wf ev n.1.2 _ ⟨_, evt, c, inp,
    congrArg (ReplicatedLogServiceImplementation.qyFn
      (ReplicatedLogServiceImplementation.coreCodecJ c1) evt)
      ((congrArg (fun q => q.first.second) (lK.ok.iface c1 n inp)).trans h)⟩ d]

def CtxAgrees {X Y E M L K : Type}
    (lK : LSLeafK ((X × RSMCore.Node) × Y) E M L K)
    (wf : Runtime.Message → Bool) : Prop :=
  ∀ {Operation Result : Type} (opcodec : Codec.Bytes Operation)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (n : (X × RSMCore.Node) × Y)
    (sys : ProgramQuery.Cryptography L) (evt : Event) (qF : FrontendAPI.Query)
    (qX : ExecutorAPI.Query Result) (ctx : ReplicationServiceAPI.Context Operation),
    let c1 := SumCodec2Example.codec1 (SumCodec2Example.codec2 codec)
    let e1 := ProgramBuilderSum2Example.eventFor (SumCodec2Example.codec2 codec).dec 1
      (ProgramBuilderSum2Example.eventFor codec.dec 2 evt)
    let v0 := ReplicatedLogServiceImplementation.viewQuery c1 evt
      (lK.c.qOf (lK.c.q c1 n { sys := sys, evt := evt }))
    let d0 := ReplicatedLogServiceImplementation.stepDecision c1 evt v0 qF.checkRequest
    let v1 := ReplicatedLogServiceImplementation.viewQuery c1 e1
      (lK.c.qOf (lK.c.q c1 n { sys := sys, evt := e1 }))
    let d1 := ReplicatedLogServiceImplementation.stepDecision c1 e1 v1 qF.checkRequest
    RSMRootFused.contextS opcodec codec evt
        ⟨qF, ⟨lsQuery wf c1 evt (pin wf v0 d0) d0, qX⟩⟩ ctx =
      RSMRootFused.contextS opcodec codec evt
        ⟨qF, ⟨lsQuery wf c1 e1 (pin wf v1 d1) d1, qX⟩⟩ ctx

theorem encSite {M : Type} (codec : Codec.Bytes (RSMImplementation.Message2 M))
    (enc : Codec.Encoder (RSMImplementation.Message2 M) Codec.BytesT)
    (henc : codec.enc = enc) :
    (SumCodec2Example.codec1 (SumCodec2Example.codec2 codec)).enc =
      SumCodec2.encode1 (SumCodec2.encode2 enc) := by
  subst henc; rfl

abbrev LedgerR := Option (ExecutionLedger.Ledger × List ExecutionLedger.Command ×
  List ExecutionLedger.Key)

theorem ledgerSide {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (qJ : ReplicatedLogServiceAPI.QueryJ)
    (qy : ReplicatedLogServiceImplementation.Query3)
    (ctx : ReplicatedLogServiceAPI.Context) (d : ExecutionLedger.Decision)
    (u : LogAPI.UnsealQ) (p : EpochMultiviewAPI.CheckPayloadAtQ)
    (e : EpochMultiviewAPI.CheckEpochQ) (w : LogAPI.CheckEpochQ)
    (m : LogAPI.MergeQ) (n : RSMCore.Node) :
    ∀ x, ledgerAt wf n d evt = some x → x.1 = LogManagerImplementation.stepped n.1
      (splitJ codec evt qJ (ReplicatedLogServiceImplementation.contextHelperWithS wf codec
        evt qy ctx d u p e w m)).first.second.first := by
  intro x hx
  cases evt with
  | message msg sigs => cases hx; rfl
  | interrupt => cases hx
  | timeout t => cases hx

@[inline] def routedFirst {A B : Type} : Option (JoinProgram2Sum.U2 A B) → Bool
  | some (.first _) => true
  | _ => false

theorem eventFor_rF {A B : Type} (dec : Codec.Decoder (JoinProgram2Sum.U2 A B) Codec.BytesT)
    (msg : Runtime.Message) (sigs : List Signature) (h : routedFirst (dec msg) = false) :
    ProgramBuilderSum2Example.eventFor dec 1 (.message msg sigs) = .interrupt := by
  simp only [ProgramBuilderSum2Example.eventFor]
  rcases hd : dec msg with _ | (v | v)
  · rfl
  · rw [hd] at h; cases h
  · rfl

theorem projP1_rF {A B : Type} (p : Codec.Bytes A) (c : Codec.Bytes (JoinProgram2Sum.U2 A B))
    (msg : Runtime.Message) (sigs : List Signature) (h : routedFirst (c.dec msg) = false) :
    DecAt.projP1 p c (.message msg sigs) = p := by
  simp only [DecAt.projP1]
  rcases hd : c.dec msg with _ | (v | v)
  · rfl
  · rw [hd] at h; cases h
  · rfl

theorem specOf_dec_self {M : Type} (c : Codec.Bytes M) (msg : Runtime.Message)
    (r : Option M) : (ProgramBuilder.specOf c msg r).dec msg = r := by
  simp [ProgramBuilder.specOf, ProgramBuilder.sameBytes_iff]

@[inline] def routedFF {A B C : Type} : Option (JoinProgram2Sum.U2 (JoinProgram2Sum.U2 A B) C) →
    Bool
  | some (.first (.first _)) => true
  | _ => false

@[inline] def decAt {M : Type} (cd : Codec.Bytes M) : Event → Option M
  | .message msg _ => cd.dec msg
  | _ => none

theorem snapshot_eta {Result : Type} (ls : ReplicatedLogServiceAPI.Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) (xc : ExecutorAPI.Query Result) (run : Bool) :
    ReplicaImplementation.snapshot ls chk xc run =
      fun _ => xc.snapshotAfter none (ReplicaImplementation.cmds ls chk run ()) := rfl

section X
variable {NF X Y E M L NX Machine Operation Result K S : Type}
  (fep : FELeaf NF E L) (lK : LSLeafK ((X × RSMCore.Node) × Y) E M L K)
  (hmc : ∀ codec n (inp : ProgramQuery.Input L), ∃
      (c : Codec.Bytes RSMCore.Message),
    (lK.leaf.iface codec n inp).first.second =
      (RSMCore.leaf (Env := E) (LazySig := L)).iface c n.1.2 inp)
  (rdS : Codec.Encoder (ReplicatedLogServiceAPI.Message3 M) Codec.BytesT → S)
  (qOfFE : S → K → ReplicatedLogServiceAPI.QueryJ)
  (hqE : ∀ e cd n i, cd.enc = e →
    qOfFE (rdS e) (lK.c.q cd n i) = lK.c.qOf (lK.c.q cd n i))
  (xcp : XCLeaf NX E L Machine Result)
  (xs : NX → ExecutorAPI.Install → List ExecutorAPI.Command →
    NX × NX × List (ExecutorAPI.Key × Runtime.Message))
  (xsnap : NX → Runtime.Message)
  (hx : ∀ c n (inp : Runtime.Input E ExecutorAPI.Context L),
    (∀ t, inp.evt ≠ .timeout t) →
      xcp.handle c n inp = ((xs n (inp.ctx.install ()) (inp.ctx.cmds ())).2.1,
        inp.env))
  (hxn : ∀ n, (xs n none []).2.1 = n)
  (xq : NX → ExecutorAPI.Query Result)
  (hxq : ∀ c n i, xcp.iface c n i = xq n)
  (hr : ∀ n, (xq n).allResults = fun inst cmds => (xs n inst cmds).2.2)
  (hs : ∀ n inst cmds, xsnap (xs n inst cmds).1 = (xq n).snapshotAfter none cmds)
  (wf : Runtime.Message → Bool)
  (hctx : CtxAgrees lK wf) (opcodec : Codec.Bytes Operation)
  (rcodec : Codec.Bytes Result)
  (enc : Codec.Encoder (RSMImplementation.Message2 M) Codec.BytesT)
  (root0 : Codec.Bytes (RSMImplementation.Message2 M))
  (pF : Codec.Bytes FrontendAPI.Message)
  (pR : Codec.Bytes (JoinProgram2Sum.U2 (ReplicatedLogServiceAPI.Message3 M)
    ExecutorAPI.Message))
  (pL : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
  (pX : Codec.Bytes ExecutorAPI.Message)
  (hpF : SumCodec2.codec1 root0 = pF) (hpR : SumCodec2.codec2 root0 = pR)
  (hpL : SumCodec2.codec1 (SumCodec2.codec2 root0) = pL)
  (hpX : SumCodec2.codec2 (SumCodec2.codec2 root0) = pX)
  (fchk : NF → ProgramQuery.Input L → ReplicatedLogServiceAPI.CheckQ)
  (hchk : ∀ n i, (fep.iface pF n i).checkRequest = fchk n i)
  (fus : NF → ProgramQuery.Input L → LogAPI.UnsealQ)
  (hus : ∀ n i, fus n i = ReplicatedLogServiceImplementation.unseal_ (fchk n i))
  (tw0 : QueryShare.Compiled ((X × RSMCore.Node) × Y) E (ReplicatedLogServiceAPI.Message3 M)
      ReplicatedLogServiceAPI.ContextJ L ReplicatedLogServiceAPI.QueryJ K)
  (hT : QueryShare.AgreesP pL lK.c tw0)
  (twL0 : Memo.Staged (Codec.Bytes (ReplicatedLogServiceAPI.Message3 M) →
      ((X × RSMCore.Node) × Y) → Runtime.Input E ReplicatedLogServiceAPI.ContextJ L →
      Option K → LedgerR → ((X × RSMCore.Node) × Y) × E))
  (hL : ∀ cd n inp k (r : LedgerR),
    (∀ x, r = some x → x.1 = LogManagerImplementation.stepped n.1.2.1
      inp.ctx.first.second.first) →
    twL0.fn cd n inp k r = tw0.h cd n inp k)
  (twI : ((X × RSMCore.Node) × Y) → Runtime.Input E ReplicatedLogServiceAPI.ContextJ L → K →
    ((X × RSMCore.Node) × Y) × E)
  (hI : ∀ cd n (inp : Runtime.Input E ReplicatedLogServiceAPI.ContextJ L) k,
    inp.evt = .interrupt → twL0.fn cd n inp (some k) none = twI n inp k)
  (twG : ((X × RSMCore.Node) × Y) → Runtime.Input E ReplicatedLogServiceAPI.ContextJ L → K →
    LedgerR → ((X × RSMCore.Node) × Y) × E)
  (hG : ∀ cd n (inp : Runtime.Input E ReplicatedLogServiceAPI.ContextJ L) qi r,
    routedFF (decAt cd inp.evt) = true → qi.evt = inp.evt →
      twL0.fn cd n inp (some (tw0.q cd n qi)) r = twG n inp (tw0.q cd n qi) r)
  (feM : Codec.Bytes FrontendAPI.Message → NF → Runtime.Procedures E L → E →
    (Unit → List (FrontendAPI.Key × Runtime.Message)) → (Unit → Nat) →
    Runtime.Message → List Signature → NF × E)
  (hFM : ∀ cd n (inp : Runtime.Input E FrontendAPI.Context L) msg sigs,
    inp.evt = .message msg sigs →
      fep.handle cd n inp = feM cd n inp.sys inp.env inp.ctx.results inp.ctx.epoch msg sigs)
  (F : Finset PublicKey)
  (codec : Codec.Bytes (RSMImplementation.Message2 M))
  (henc : codec.enc = enc) (hroot : codec = root0)
  (node : NF × (((X × RSMCore.Node) × Y) × NX))
  (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L)

open Memo in
noncomputable def origStepMLKX :
    ((NF × (((X × RSMCore.Node) × Y) × NX)) × E) ×
      ReplicationServiceAPI.Query Operation Result :=
  let evt := input.evt
  let sysq : ProgramQuery.Cryptography L :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let sysS := ZeroExtensionProgram.filterSys F input.sys
  let sysqS : ProgramQuery.Cryptography _ :=
    { sign := sysS.sign, verify := sysS.verify, hash := sysS.hash }
  let xR := cached (.static "eR") (SumCodec2.encode2 enc)
  let x1 := cached (.static "e1") (SumCodec2.encode1 xR)
  let cF := cachedP (.codec [0]) (DecAt.projP1 pF codec evt)
    (SumCodec2Example.codec1 codec)
    (DecAt.projP1_eq evt (by rw [hroot]; exact hpF))
  let cR := cachedP (.codec [1]) (DecAt.projP2 pR codec evt)
    (SumCodec2Example.codec2 codec)
    (DecAt.projP2_eq evt (by rw [hroot]; exact hpR))
  let c1 := cachedP (.codec [1, 0]) (DecAt.projP1 pL cR evt)
    (SumCodec2Example.codec1 cR)
    (DecAt.projP1_eq evt (show SumCodec2.codec1 (SumCodec2.codec2 codec) = pL by
      rw [hroot]; exact hpL))
  let c2 := cachedP (.codec [1, 1]) (DecAt.projP2 pX cR evt)
    (SumCodec2Example.codec2 cR)
    (DecAt.projP2_eq evt (show SumCodec2.codec2 (SumCodec2.codec2 codec) = pX by
      rw [hroot]; exact hpX))
  let eF := ProgramBuilderSum2Example.eventFor codec.dec 1 evt
  let eR := ProgramBuilderSum2Example.eventFor codec.dec 2 evt
  let e1 := ProgramBuilderSum2Example.eventFor cR.dec 1 eR
  let e2 := ProgramBuilderSum2Example.eventFor cR.dec 2 eR
  let qF := cached (.childQuery [0]) (fep.iface cF node.1 { sys := sysq, evt := evt })
  let kL := cachedP (.named "childCache")
    (tw0.q c1 node.2.1 { sys := sysqS, evt := e1 })
    (lK.c.q c1 node.2.1 { sys := sysqS, evt := e1 })
    (congrFun (congrFun (QueryShare.agreesP_at hT
      (show SumCodec2.codec1 (SumCodec2.codec2 codec) = pL by rw [hroot]; exact hpL)).1 _) _).symm
  let sR := cached (.static "reader") (rdS x1)
  let qL := cachedP (.childQuery [1, 0]) (qOfFE sR kL) (lK.c.qOf kL)
    (hqE _ c1 node.2.1 { sys := sysqS, evt := e1 } (encSite codec enc henc)).symm
  let qV := cached (.named "view") (ReplicatedLogServiceImplementation.viewQuery c1 e1 qL)
  let sU := cachedP (.named "unseal")
    (stepReqBox (fus node.1 { sys := sysq, evt := evt }) evt).fn
    (ReplicatedLogServiceImplementation.unseal_ qF.checkRequest)
    (unsealSite fep codec root0 pF hroot hpF fchk hchk fus hus node.1
      { sys := sysq, evt := evt } evt)
  let sP := ReplicatedLogServiceImplementation.checkSummary qV.first.first qV.first.second
  let sE := qV.second.checkEpoch sP
  let sW := ReplicatedLogServiceImplementation.checkWithin sE
    qV.first.second.checkCheckpoint
  let sM := ReplicatedLogServiceImplementation.mergeWithin qV.second.merge
    (qV.first.second.window ())
  let d := cached .decision
    (ReplicatedLogServiceImplementation.stepDecisionS c1 e1 qV sU sW sM)
  let r := cached .ledgerStep (ledgerAt wf node.2.1.1.2 d e1)
  let qP := cachedP (.named "pin") (pinLedgerR wf r qV d) (pin wf qV d)
    (pinSiteE lK hmc wf c1 e1 node.2.1 { sys := sysqS, evt := e1 } d e1)
  let run := RSMImplementation.logMessage codec evt
  let lq := lsQueryS wf c1 e1 qP d sP sE sW sM
  let xd : Sum (NX × NX × List (ExecutorAPI.Key × Runtime.Message)) NX :=
    cached (.named "exec") (if run then
      .inl (xs node.2.2
        (ReplicatedLogServiceImplementation.installNowDS wf c1 e1 qP d sP sE sU sW sM)
        (lq.delivered qF.checkRequest))
      else .inr node.2.2)
  let qX : ExecutorAPI.Query Result := match xd with
    | .inl _ => ⟨fun _ _ => ByteArray.empty, fun _ _ => []⟩
    | .inr n0 => xcp.iface c2 n0 { sys := sysqS, evt := evt }
  let v0 := ReplicatedLogServiceImplementation.viewQuery c1 evt
    (lK.c.qOf (lK.c.q c1 node.2.1 { sys := sysqS, evt := evt }))
  let d0 := ReplicatedLogServiceImplementation.stepDecision c1 evt v0 qF.checkRequest
  let ctxR := cachedP (.named "ctxR")
    (RSMRootFused.contextS opcodec codec evt
      { first := qF, second := { first := lq, second := qX } }
      input.ctx)
    (RSMRootFused.contextS opcodec codec evt
      ⟨qF, ⟨lsQuery wf c1 evt (pin wf v0 d0) d0, qX⟩⟩ input.ctx)
    (hctx opcodec codec node.2.1 sysqS evt qF qX input.ctx)
  let ctxF : FrontendAPI.Context := { ctxR.first with
    results := fun _ => match xd with | .inl r => r.2.2 | .inr _ => [] }
  let ctxS : ReplicatedLogServiceAPI.Context := { ctxR.second.first with
    snapshot := fun u => match xd with
      | .inl r => xsnap r.1
      | .inr _ => ctxR.second.first.snapshot u }
  let rF := fep.handle cF node.1
    { sys := input.sys, env := input.env, ctx := ctxF, evt := eF }
  let ctxL := splitJ c1 e1 qL
    (ReplicatedLogServiceImplementation.contextHelperWithS wf c1 e1 qP ctxS d sU sP sE
      sW sM)
  let r1 := twL0.fn c1 node.2.1
    { sys := sysS, env := rF.2, ctx := ctxL, evt := e1 } (some kL) r
  let r2 := match xd with
    | .inl r => (r.2.1, r1.2)
    | .inr n0 => xcp.handle c2 n0
        { sys := sysS, env := r1.2, ctx := ctxR.second.second, evt := e2 }
  (((rF.1, (r1.1, r2.1)), r2.2), RSMImplementation.interface rcodec codec evt
    ⟨qF, none⟩)

include hx hxq hr hs hL in
theorem origStepMLKX_eq :
    origStepMLKX fep lK hmc rdS qOfFE hqE xcp xs xsnap wf hctx opcodec rcodec enc root0 pF pR pL pX hpF hpR hpL hpX fchk hchk fus hus tw0 hT twL0 F
        codec henc hroot node input =
      origStepQ fep lK.leaf xcp wf opcodec rcodec F codec node input := by
  refine Eq.trans ?_ (origStepMK_eq fep lK xcp wf opcodec rcodec F codec node input)
  obtain ⟨sys, env, ctx, evt⟩ := input
  obtain ⟨nF, nK, nX⟩ := node
  simp only [origStepMLKX, origStepMK, Memo.cached, Memo.cachedP]
  have hc1 : SumCodec2.codec1 (SumCodec2.codec2 codec) = pL := by rw [hroot]; exact hpL
  rw [hL]
  swap
  · exact ledgerSide _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [(QueryShare.agreesP_at hT hc1).2.2]
  cases evt with
  | timeout t => rfl
  | interrupt => rfl
  | message msg sigs =>
    by_cases hlog : RSMImplementation.logMessage codec (.message msg sigs) = true
    · rw [sameEvent_spec codec (.message msg sigs) hlog]
      simp only [hlog, ↓reduceIte, contextS, ReplicaImplementation.results,
        ReplicaImplementation.snapshot, ReplicaImplementation.cmds,
        ReplicaImplementation.install, hxq, hr, hs]
      rw [hx]
      · rfl
      · exact RSMMain.eventFor_ne_timeout _ _ _ (RSMMain.eventFor_ne_timeout _ _ _
          (fun t ht => Event.noConfusion ht))
    · have hlog' : RSMImplementation.logMessage codec (.message msg sigs) = false := by
        simpa using hlog
      simp only [hlog', Bool.false_eq_true, ↓reduceIte, contextS,
        ReplicaImplementation.results, ReplicaImplementation.snapshot,
        ReplicaImplementation.cmds, ReplicaImplementation.install]
      rfl

derive_route origStepFEg (sR : S) (msg : Runtime.Message) (sigs : List Signature)
    (vF : FrontendAPI.Message)
    (hsR : sR = rdS (SumCodec2.encode1 (SumCodec2.encode2 enc)))
    (hev : input.evt = .message msg sigs) (hd : codec.dec msg = some (.first vF)) :
    origStepMLKX fep lK hmc rdS qOfFE hqE xcp xs xsnap wf hctx opcodec rcodec enc root0
      pF pR pL pX hpF hpR hpL hpX fchk hchk fus hus tw0 hT twL0 F codec henc hroot node input
  using [Memo.cached, Memo.cachedP_eq, hev, hd, ← hsR, DecAt.projP1, DecAt.projP2,
    ProgramBuilderSum2Example.eventFor, RSMImplementation.logMessage,
    ProgramBuilderSum2Example.tagOf, ledgerAt, (by decide : ((1 : Nat) = 2) = False),
    ite_false, ite_true, Bool.false_eq_true, RSMRootFused.contextS,
    ReplicaImplementation.cmds, ReplicaImplementation.install,
    (show pR.dec msg = none by
      rw [← hpR, ← hroot]; simp only [SumCodec2.codec2, SumCodec2.decode2, hd]),
    hI _ _ ⟨_, _, _, .interrupt⟩ _ rfl,
    hx _ _ ⟨_, _, _, .interrupt⟩ (fun _ h => Event.noConfusion h), snapshot_eta,
    hFM _ _ ⟨_, _, _, .message _ _⟩ _ _ rfl, hxn]
  zeta [ProgramBuilder.specOf, SumCodec2.encode1, SumCodec2.encode2]
  absent [twL0, xcp.handle, fep.handle] lazy [qX, xc] inline

derive_route origStepLog (sR : S) (msg : Runtime.Message) (sigs : List Signature)
    (vL : ProtocolDefinitions.SeqNum × M)
    (hsR : sR = rdS (SumCodec2.encode1 (SumCodec2.encode2 enc)))
    (hev : input.evt = .message msg sigs)
    (hd : codec.dec msg = some (.second (.first (.first (.first vL))))) :
    origStepMLKX fep lK hmc rdS qOfFE hqE xcp xs xsnap wf hctx opcodec rcodec enc root0
      pF pR pL pX hpF hpR hpL hpX fchk hchk fus hus tw0 hT twL0 F codec henc hroot node input
  using [Memo.cached, Memo.cachedP_eq, hev, hd, ← hsR, DecAt.projP1, DecAt.projP2,
    specOf_dec_self,
    ProgramBuilderSum2Example.eventFor, RSMImplementation.logMessage,
    ProgramBuilderSum2Example.tagOf, ledgerAt, (by decide : ((2 : Nat) = 1) = False),
    ite_false, ite_true, Bool.false_eq_true, decAt, routedFF, eq_self_iff_true,
    ↓reduceIte, hG]
  zeta [ProgramBuilder.specOf, SumCodec2.encode1, SumCodec2.encode2]
  share [QueryShare.Compiled.q] absent [twL0] inline

derive_route origStepCold (sR : S) (msg : Runtime.Message) (sigs : List Signature)
    (hsR : sR = rdS (SumCodec2.encode1 (SumCodec2.encode2 enc)))
    (hev : input.evt = .message msg sigs)
    (hF : routedFirst (codec.dec msg) = false) :
    origStepMLKX fep lK hmc rdS qOfFE hqE xcp xs xsnap wf hctx opcodec rcodec enc root0
      pF pR pL pX hpF hpR hpL hpX fchk hchk fus hus tw0 hT twL0 F codec henc hroot node input
  using [Memo.cached, Memo.cachedP_eq, hev, ← hsR, eventFor_rF, projP1_rF, hF]
  zeta [ProgramBuilder.specOf, SumCodec2.encode1, SumCodec2.encode2]

derive_route origStepInt (sR : S)
    (hsR : sR = rdS (SumCodec2.encode1 (SumCodec2.encode2 enc)))
    (hev : input.evt = .interrupt) :
    origStepMLKX fep lK hmc rdS qOfFE hqE xcp xs xsnap wf hctx opcodec rcodec enc root0
      pF pR pL pX hpF hpR hpL hpX fchk hchk fus hus tw0 hT twL0 F codec henc hroot node input
  using [Memo.cached, Memo.cachedP_eq, hev, ← hsR, DecAt.projP1, DecAt.projP2,
    ProgramBuilderSum2Example.eventFor, RSMImplementation.logMessage, ledgerAt,
    ite_false, ite_true, Bool.false_eq_true, RSMRootFused.contextS,
    ReplicaImplementation.cmds, ReplicaImplementation.install,
    hI _ _ ⟨_, _, _, .interrupt⟩ _ rfl,
    hx _ _ ⟨_, _, _, .interrupt⟩ (fun _ h => Event.noConfusion h), snapshot_eta, hxn]
  zeta [ProgramBuilder.specOf, SumCodec2.encode1, SumCodec2.encode2]
  absent [twL0, xcp.handle] lazy [qX, xc] inline

derive_route origStepTO (sR : S) (t : Time)
    (hsR : sR = rdS (SumCodec2.encode1 (SumCodec2.encode2 enc)))
    (hev : input.evt = .timeout t) :
    origStepMLKX fep lK hmc rdS qOfFE hqE xcp xs xsnap wf hctx opcodec rcodec enc root0
      pF pR pL pX hpF hpR hpL hpX fchk hchk fus hus tw0 hT twL0 F codec henc hroot node input
  using [Memo.cached, Memo.cachedP_eq, hev, ← hsR, DecAt.projP1, DecAt.projP2,
    ProgramBuilderSum2Example.eventFor, RSMImplementation.logMessage, ledgerAt,
    ite_false, ite_true, Bool.false_eq_true, RSMRootFused.contextS]
  zeta [ProgramBuilder.specOf, SumCodec2.encode1, SumCodec2.encode2]

derive_dispatch origStepD (sR : S)
    (hsR : sR = rdS (SumCodec2.encode1 (SumCodec2.encode2 enc))) :
    origStepMLKX fep lK hmc rdS qOfFE hqE xcp xs xsnap wf hctx opcodec rcodec enc root0
      pF pR pL pX hpF hpR hpL hpX fchk hchk fus hus tw0 hT twL0 F codec henc hroot node input
  via
    match hev : input.evt with
    | .message msg sigs =>
      match hd : codec.dec msg with
      | some (.first _) => route% origStepFEg
      | some (.second (.first (.first (.first _)))) => route% origStepLog
      | some (.second (.first (.first (.second _)))) => route% origStepCold
      | some (.second (.first (.second _))) => route% origStepCold
      | some (.second (.second _)) => route% origStepCold
      | none => route% origStepCold
    | .interrupt => route% origStepInt
    | .timeout _ => route% origStepTO
  discharging (rw [hd]; rfl)
  inline

end X

end RSMRootFused

namespace RSMMain

derive_cached leavesKP from leaves unfolding [LogImplementation.fold1Fast]
  returning (lmce, xcp)

theorem rootP_eq {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (c : Codec.Bytes RootMsg) :
    DecAt.codecOfE c rootDec rootEnc = rootCodecSrc (Env := Env) (LazySig := LazySig) A init0 :=
  rootCodec.eq (Env := Env) (LazySig := LazySig) A init0

theorem rootP_F {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (c : Codec.Bytes RootMsg) :
    SumCodec2.codec1 (DecAt.codecOfE c rootDec rootEnc) =
      DecAt.posCodec (SumCodec2.encode1 (DecAt.codecOfE c rootDec rootEnc).enc)
        rootCodec.pos_0 :=
  DecAt.posCodec_eq (rootCodec.pos_0_root A init0 c) rfl

theorem rootP_R {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (c : Codec.Bytes RootMsg) :
    SumCodec2.codec2 (DecAt.codecOfE c rootDec rootEnc) =
      DecAt.posCodec (SumCodec2.encode2 (DecAt.codecOfE c rootDec rootEnc).enc)
        rootCodec.pos_1 :=
  DecAt.posCodec_eq (rootCodec.pos_1_root A init0 c) rfl

theorem rootP_L {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (c : Codec.Bytes RootMsg) :
    SumCodec2.codec1 (SumCodec2.codec2 (DecAt.codecOfE c rootDec rootEnc)) =
      DecAt.posCodec (SumCodec2.encode1 (SumCodec2.encode2
        (DecAt.codecOfE c rootDec rootEnc).enc)) rootCodec.pos_1_0 :=
  DecAt.posCodec_eq (rootCodec.pos_1_0_root A init0 c) rfl

theorem rootP_X {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (c : Codec.Bytes RootMsg) :
    SumCodec2.codec2 (SumCodec2.codec2 (DecAt.codecOfE c rootDec rootEnc)) =
      DecAt.posCodec (SumCodec2.encode2 (SumCodec2.encode2
        (DecAt.codecOfE c rootDec rootEnc).enc)) rootCodec.pos_1_1 :=
  DecAt.posCodec_eq (rootCodec.pos_1_1_root A init0 c) rfl

@[reducible, inline] def posLS (e : Codec.Encoder RootMsg Codec.BytesT) :=
  DecAt.posCodec (SumCodec2.encode1 (SumCodec2.encode2 e)) rootCodec.pos_1_0
@[reducible, inline] def posLC (e : Codec.Encoder RootMsg Codec.BytesT) :=
  DecAt.posCodec (SumCodec2.encode1 (posLS e).enc) rootCodec.pos_1_0_0
@[reducible, inline] def posE (e : Codec.Encoder RootMsg Codec.BytesT) :=
  DecAt.posCodec (SumCodec2.encode2 (posLS e).enc) rootCodec.pos_1_0_1
@[reducible, inline] def posLog (e : Codec.Encoder RootMsg Codec.BytesT) :=
  DecAt.posCodec (SumCodec2.encode1 (posLC e).enc) rootCodec.pos_1_0_0_0
@[reducible, inline] def posCore (e : Codec.Encoder RootMsg Codec.BytesT) :=
  DecAt.posCodec (SumCodec2.encode2 (posLC e).enc) rootCodec.pos_1_0_0_1
@[reducible, inline] def posLM (e : Codec.Encoder RootMsg Codec.BytesT) :=
  DecAt.posCodec (SumCodec2.encode1 (posCore e).enc) rootCodec.pos_1_0_0_1_0
@[reducible, inline] def posCR (e : Codec.Encoder RootMsg Codec.BytesT) :=
  DecAt.posCodec (SumCodec2.encode2 (posCore e).enc) rootCodec.pos_1_0_0_1_1

theorem part1_of {M1 M2 : Type} {c : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)}
    {g : DecAt.Dec (JoinProgram2Sum.U2 M1 M2)} {g1 : DecAt.Dec M1}
    {e : Codec.Encoder (JoinProgram2Sum.U2 M1 M2) Codec.BytesT}
    (hs : DecAt.Spec c g) (he : c.enc = e) (h1 : DecAt.Spec (SumCodec2.codec1 c) g1) :
    SumCodec2.codec1 (DecAt.posCodec e g) = DecAt.posCodec (SumCodec2.encode1 e) g1 := by
  subst he; rw [← DecAt.posCodec_eq hs rfl]; exact DecAt.posCodec_eq h1 rfl

theorem part2_of {M1 M2 : Type} {c : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)}
    {g : DecAt.Dec (JoinProgram2Sum.U2 M1 M2)} {g2 : DecAt.Dec M2}
    {e : Codec.Encoder (JoinProgram2Sum.U2 M1 M2) Codec.BytesT}
    (hs : DecAt.Spec c g) (he : c.enc = e) (h2 : DecAt.Spec (SumCodec2.codec2 c) g2) :
    SumCodec2.codec2 (DecAt.posCodec e g) = DecAt.posCodec (SumCodec2.encode2 e) g2 := by
  subst he; rw [← DecAt.posCodec_eq hs rfl]; exact DecAt.posCodec_eq h2 rfl

derive_route feMsg {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node) (rt : Runtime.Input Env FrontendAPI.Context LazySig)
    (msg : Runtime.Message) (sigs : List Signature) (hev : rt.evt = .message msg sigs) :
    FrontendImplementation.handle codec node rt
  using [hev, FrontendImplementation.handleHelper, FrontendImplementation.ownStep,
    FrontendImplementation.issueStep, FrontendImplementation.skipsReplies,
    FrontendImplementation.notifiedOf, FrontendImplementation.replyNodeCol,
    FrontendImplementation.replyEnv, FrontendImplementation.trackView, Runtime.Input.atNodes,
    FrontendImplementation.readReplyRel_atNodes, FrontendImplementation.rereply_atNodes,
    FrontendImplementation.submit_atNodes, FrontendImplementation.replyAll_atNodes,
    FrontendImplementation.replyOne_atNodes]
  readset [rt] inline

theorem posF_feDec (e : Codec.Encoder FrontendAPI.Message Codec.BytesT)
    (d : Codec.BytesT) :
    (DecAt.posCodec e rootCodec.pos_0).dec d = FrontendImplementation.feDec d := by
  simp only [DecAt.posCodec, rootCodec.pos_0, DecAt.tag, FrontendImplementation.feDec,
    beq_iff_eq, Nat.zero_add]

theorem chk_posF {Env LazySig : Type}
    (e : Codec.Encoder FrontendAPI.Message Codec.BytesT)
    (n : FrontendImplementation.Node) (i : ProgramQuery.Input LazySig) :
    ((FrontendImplementation.leaf (Env := Env) (LazySig := LazySig)).iface
        (DecAt.posCodec e rootCodec.pos_0) n i).checkRequest =
      FrontendImplementation.checkRequestFast n (i.atNodes n.params.dir) :=
  FrontendImplementation.checkRequest_eq_fast _ (posF_feDec e) n _

section Steps
variable {Env LazySig : Type} (A : ReplicationServiceAPI.App)
  [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) {K S : Type}
  (lK : RSMRootFused.LSLeafK (LogServiceNode LazySig) Env (Nat ×
    JoinProgram3.U3 PreprepareImplementation.Message
      EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message)
    LazySig K)
  (hmc : ∀ codec n (inp : ProgramQuery.Input LazySig), ∃
      (c : Codec.Bytes RSMCore.Message),
    (lK.leaf.iface codec n inp).first.second =
      (RSMCore.leaf (Env := Env) (LazySig := LazySig)).iface c n.1.2 inp)
  (rdS : Codec.Encoder (ReplicatedLogServiceAPI.Message3 (Nat ×
    JoinProgram3.U3 PreprepareImplementation.Message
      EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message)) Codec.BytesT → S)
  (qOfFE : S → K → ReplicatedLogServiceAPI.QueryJ)
  (hqE : ∀ e cd n i, cd.enc = e →
    qOfFE (rdS e) (lK.c.q cd n i) = lK.c.qOf (lK.c.q cd n i))
  (hctx : RSMRootFused.CtxAgrees lK (RSMImplementation.wellformed A.opcodec))
  (twP : Codec.Encoder RootMsg Codec.BytesT →
    QueryShare.Compiled (LogServiceNode LazySig) Env (ReplicatedLogServiceAPI.Message3 (Nat ×
      JoinProgram3.U3 PreprepareImplementation.Message
        EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message))
      ReplicatedLogServiceAPI.ContextJ LazySig ReplicatedLogServiceAPI.QueryJ K)
  (hTP : ∀ c : Codec.Bytes RootMsg, QueryShare.AgreesP
    (posLS (DecAt.codecOfE c rootDec rootEnc).enc) lK.c
    (twP (DecAt.codecOfE c rootDec rootEnc).enc))
  (twLP : Codec.Encoder RootMsg Codec.BytesT →
    Memo.Staged (Codec.Bytes (ReplicatedLogServiceAPI.Message3 (Nat ×
      JoinProgram3.U3 PreprepareImplementation.Message
        EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message)) →
      LogServiceNode LazySig → Runtime.Input Env ReplicatedLogServiceAPI.ContextJ LazySig →
      Option K → RSMRootFused.LedgerR → LogServiceNode LazySig × Env))
  (hLP : ∀ e cd n inp k (r : RSMRootFused.LedgerR),
    (∀ x, r = some x → x.1 = LogManagerImplementation.stepped n.1.2.1
      inp.ctx.first.second.first) →
    (twLP e).fn cd n inp k r = (twP e).h cd n inp k)
  (twIP : Codec.Encoder RootMsg Codec.BytesT → LogServiceNode LazySig →
    Runtime.Input Env ReplicatedLogServiceAPI.ContextJ LazySig → K →
    LogServiceNode LazySig × Env)
  (hIP : ∀ e cd n (inp : Runtime.Input Env ReplicatedLogServiceAPI.ContextJ LazySig) k,
    inp.evt = .interrupt → (twLP e).fn cd n inp (some k) none = twIP e n inp k)
  (twGP : Codec.Encoder RootMsg Codec.BytesT → LogServiceNode LazySig →
    Runtime.Input Env ReplicatedLogServiceAPI.ContextJ LazySig → K → RSMRootFused.LedgerR →
    LogServiceNode LazySig × Env)
  (hGP : ∀ e cd n (inp : Runtime.Input Env ReplicatedLogServiceAPI.ContextJ LazySig) qi r,
    RSMRootFused.routedFF (RSMRootFused.decAt cd inp.evt) = true → qi.evt = inp.evt →
      (twLP e).fn cd n inp (some ((twP e).q cd n qi)) r =
        twGP e n inp ((twP e).q cd n qi) r)
  (memo : Bool)
  (node : Node LazySig A.Machine A.Result)
  (input : Runtime.Input Env (ReplicationServiceAPI.Context A.Operation) LazySig)

@[inline]
def stepR : StepBox Env LazySig A.Machine A.Operation A.Result :=
  let wf := RSMImplementation.wellformed A.opcodec
  let lv := leaves (Env := Env) (LazySig := LazySig) A init0
  let fep := lv.1
  let xcp := lv.2.2
  let root := DecAt.codecOfE
    (RSMRootFused.orig fep lK.leaf xcp wf init0 A.opcodec A.rcodec).codec
    rootDec rootEnc
  { fn := fun node input =>
      let codec := match input.evt with
        | .message msg _ => ProgramBuilder.specialized root msg
        | _ => root
      RSMRootFused.zwrap
        (fun F => RSMRootFused.origStepEK fep lK xcp wf A.opcodec A.rcodec F codec)
        (RSMRootFused.zeroStep fep A.opcodec A.rcodec codec) node input,
    dummy := 0 }

theorem stepR_eq
    (hl : lK.leaf = (leaves (Env := Env) (LazySig := LazySig) A init0).2.1) :
    (stepR A init0 lK).fn node input = (buildHandler A init0 node input,
       buildQueries (Env := Env) A init0 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash },
           evt := input.evt }) := by
  have hc : DecAt.codecOfE (RSMRootFused.orig (leaves (Env := Env) (LazySig := LazySig) A init0).1
      lK.leaf (leaves (Env := Env) (LazySig := LazySig) A init0).2.2
      (RSMImplementation.wellformed A.opcodec) init0 A.opcodec A.rcodec).codec rootDec rootEnc =
      (RSMRootFused.orig (leaves (Env := Env) (LazySig := LazySig) A init0).1
      lK.leaf (leaves (Env := Env) (LazySig := LazySig) A init0).2.2
      (RSMImplementation.wellformed A.opcodec) init0 A.opcodec A.rcodec).codec := by
    rw [hl]
    exact DecAt.codecOfE_eq (rootDec_spec A init0) (rootEnc_spec A init0)
  simp only [buildHandler, buildQueries, treeBuild_eq_orig, ProgramBuilder.build,
    ProgramBuilder.Runnable.build,
    ProgramBuilder.buildQueryHandler, stepR, hc]
  obtain ⟨sys, env, ctx, evt⟩ := input
  cases evt <;> simp only [ProgramBuilder.specialized_eq,
    ProgramBuilder.specializeCodec_eq]
  all_goals
    rw [← hl]
    refine Eq.trans ?_ (RSMRootFused.origStepQ_eq _ _ _ _ init0 _ _ _ node _
      (leaves_x A init0))
    apply RSMRootFused.zwrap_congr
    · intro F n
      exact RSMRootFused.origStepEK_eq _ _ _ _ _ _ _ _ _ _
    · intro nf
      rfl

@[inline] def memoIn {E C L : Type} (memo : Bool) (dir : Runtime.Directory.Indexed)
    (gate : RSMRootFused.MemoKey) (i : Runtime.Input E C L) : Runtime.Input E C L :=
  match memo with
  | true => ⟨memoSysS dir gate i, i.env, i.ctx, i.evt⟩
  | false => i

theorem memoIn_eq {E C L : Type} (memo : Bool) (dir : Runtime.Directory.Indexed)
    (gate : RSMRootFused.MemoKey) (i : Runtime.Input E C L) : memoIn memo dir gate i = i := by
  cases memo
  · rfl
  · exact (memoSys_split dir gate i).symm.trans (RSMRootFused.memoSys_eq dir gate i)

@[inline]
def stepRLX : StepBox Env LazySig A.Machine A.Operation A.Result :=
  let wf := RSMImplementation.wellformed A.opcodec
  let fep := FrontendImplementation.leaf (Env := Env) (LazySig := LazySig)
  let xcp := ExecutorImplementation.leaf (Env := Env) (LazySig := LazySig) A init0
  let xs := ExecutorAPI.nextR A
  let xsnap := ExecutorImplementation.snapOf A
  let root := DecAt.codecOfE
    (RSMRootFused.orig fep lK.leaf xcp wf init0 A.opcodec A.rcodec).codec
    rootDec rootEnc
  let pF := DecAt.posCodec (SumCodec2.encode1 root.enc) rootCodec.pos_0
  let pR := DecAt.posCodec (SumCodec2.encode2 root.enc) rootCodec.pos_1
  let pL := posLS root.enc
  let pX := DecAt.posCodec (SumCodec2.encode2 (SumCodec2.encode2 root.enc)) rootCodec.pos_1_1
  let tw := twP root.enc
  let twL := twLP root.enc
  let twI := twIP root.enc
  let twG := twGP root.enc
  let sR := rdS (SumCodec2.encode1 (SumCodec2.encode2 root.enc))
  { fn := fun node input =>
      match input.evt with
      | .message msg _ =>
        let codec := ProgramBuilder.specialized root msg
        RSMRootFused.zwrap
          (fun F n i => RSMRootFused.origStepD fep lK hmc rdS qOfFE hqE xcp
            xs xsnap wf hctx
            A.opcodec A.rcodec root.enc root pF pR pL pX
            (rootP_F (Env := Env) (LazySig := LazySig) A init0 _)
            (rootP_R (Env := Env) (LazySig := LazySig) A init0 _)
            (rootP_L (Env := Env) (LazySig := LazySig) A init0 _)
            (rootP_X (Env := Env) (LazySig := LazySig) A init0 _)
            (fun n i => FrontendImplementation.checkRequestFast n (i.atNodes n.params.dir))
            (fun n i => chk_posF (Env := Env) _ n i)
            (fun n i => UnsealFast.unsealFast n (i.atNodes n.params.dir))
            (fun n _ => (UnsealFast.unseal_checkRequestFast n _).symm)
            tw (hTP _) twL twI twG feMsg F codec rfl
            (ProgramBuilder.specialized_eq root msg) n
            (memoIn memo n.2.1.1.2.1.params.dir (RSMRootFused.gateOf ppGate codec i.evt) i) sR)
          (RSMRootFused.zeroStep fep A.opcodec A.rcodec codec) node input
      | .interrupt =>
        RSMRootFused.zwrap
          (fun F n i => RSMRootFused.origStepD fep lK hmc rdS qOfFE hqE xcp
            xs xsnap wf hctx
            A.opcodec A.rcodec root.enc root pF pR pL pX
            (rootP_F (Env := Env) (LazySig := LazySig) A init0 _)
            (rootP_R (Env := Env) (LazySig := LazySig) A init0 _)
            (rootP_L (Env := Env) (LazySig := LazySig) A init0 _)
            (rootP_X (Env := Env) (LazySig := LazySig) A init0 _)
            (fun n i => FrontendImplementation.checkRequestFast n (i.atNodes n.params.dir))
            (fun n i => chk_posF (Env := Env) _ n i)
            (fun n i => UnsealFast.unsealFast n (i.atNodes n.params.dir))
            (fun n _ => (UnsealFast.unseal_checkRequestFast n _).symm)
            tw (hTP _) twL twI twG feMsg F root rfl rfl n
            (memoIn memo n.2.1.1.2.1.params.dir (RSMRootFused.gateOf ppGate root i.evt) i) sR)
          (RSMRootFused.zeroStep fep A.opcodec A.rcodec root) node input
      | .timeout _ =>
        RSMRootFused.zwrap
          (fun F n i => RSMRootFused.origStepD fep lK hmc rdS qOfFE hqE xcp
            xs xsnap wf hctx
            A.opcodec A.rcodec root.enc root pF pR pL pX
            (rootP_F (Env := Env) (LazySig := LazySig) A init0 _)
            (rootP_R (Env := Env) (LazySig := LazySig) A init0 _)
            (rootP_L (Env := Env) (LazySig := LazySig) A init0 _)
            (rootP_X (Env := Env) (LazySig := LazySig) A init0 _)
            (fun n i => FrontendImplementation.checkRequestFast n (i.atNodes n.params.dir))
            (fun n i => chk_posF (Env := Env) _ n i)
            (fun n i => UnsealFast.unsealFast n (i.atNodes n.params.dir))
            (fun n _ => (UnsealFast.unseal_checkRequestFast n _).symm)
            tw (hTP _) twL twI twG feMsg F root rfl rfl n
            (memoIn memo n.2.1.1.2.1.params.dir (RSMRootFused.gateOf ppGate root i.evt) i) sR)
          (RSMRootFused.zeroStep fep A.opcodec A.rcodec root) node input,
    dummy := 0 }

theorem leaves_fe : (leaves (Env := Env) (LazySig := LazySig) A init0).1 =
    FrontendImplementation.leaf (Env := Env) (LazySig := LazySig) := rfl

theorem leaves_xc : (leaves (Env := Env) (LazySig := LazySig) A init0).2.2 =
    ExecutorImplementation.leaf (Env := Env) (LazySig := LazySig) A init0 := rfl

include hLP hIP hGP in
theorem stepRLX_eq :
    (stepRLX A init0 lK hmc rdS qOfFE hqE hctx twP hTP twLP twIP twGP memo).fn node input =
      (stepR A init0 lK).fn node input := by
  obtain ⟨sys, env, ctx, evt⟩ := input
  cases evt <;> simp only [stepRLX, stepR, memoIn_eq, leaves_fe, leaves_xc] <;>
    apply RSMRootFused.zwrap_congr <;>
    first
    | (intro nf; rfl)
    | (intro F n
       exact (RSMRootFused.origStepD.eq (hI := hIP _) (hx := xstep_handleR A init0)
          (hG := hGP _) (hFM := fun cd n inp msg sigs h => feMsg.eq cd n inp msg sigs h)
          (hxn := ExecutorAPI.nextR_idle A)
          (hsR := rfl) ..).symm.trans
        ((RSMRootFused.origStepMLKX_eq _ _ _ _ _ _ _ _ _ (xstep_handleR A init0) _
          (xstep_iface A init0) (xstep_results A) (xstep_snapshot A) (hL := hLP _) ..).trans
          (RSMRootFused.origStepEK_eq ..).symm))

def buildStepRP : StepBox Env LazySig A.Machine A.Operation A.Result :=
  stepR A init0 (leavesKP (Env := Env) (LazySig := LazySig) A init0).1

theorem buildStepRP_eq :
    (buildStepRP A init0).fn node input = (buildHandler A init0 node input,
       buildQueries (Env := Env) A init0 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash },
           evt := input.evt }) :=
  stepR_eq A init0 _ node input rfl

theorem buildStepRH_eq :
    (stepR A init0 (leavesK (Env := Env) (LazySig := LazySig) A init0).1).fn node input =
      (buildHandler A init0 node input,
       buildQueries (Env := Env) A init0 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash },
           evt := input.evt }) :=
  stepR_eq A init0 _ node input (leavesK_leaf A init0).1

end Steps

theorem epoch_leavesK {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (wf : Runtime.Message → Bool)
    (c1 : Codec.Bytes (ReplicatedLogServiceAPI.Message3 (Nat ×
      JoinProgram3.U3 PreprepareImplementation.Message
        EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message)))
    (n : LogServiceNode LazySig) (sys : ProgramQuery.Cryptography LazySig)
    (evt : Event) (hd : ∀ msg sigs, evt = .message msg sigs → c1.dec msg = none)
    (d : ExecutionLedger.Decision) :
    ReplicatedLogServiceImplementation.stepEpoch c1 evt
        (RSMRootFused.pin wf (ReplicatedLogServiceImplementation.viewQuery c1 evt
          ((leavesK (Env := Env) (LazySig := LazySig) A init0).1.c.qOf
            ((leavesK (Env := Env) (LazySig := LazySig) A init0).1.c.q c1 n
              { sys := sys, evt := evt }))) d) =
      CoreReqImplementation.epoch n.1.2.2.core := by
  rw [← kidsQuery_eq A init0]
  exact stepEpoch_undecoded _ _ _ _ _ _ wf rfl (fun _ _ _ => ⟨rfl, rfl⟩) c1 n sys evt
    hd none d

theorem ctxAgrees_leavesK {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (wf : Runtime.Message → Bool) :
    RSMRootFused.CtxAgrees (leavesK (Env := Env) (LazySig := LazySig) A init0).1 wf := by
  intro Operation Result opcodec codec n sys evt qF qX ctx
  dsimp only
  cases evt with
  | timeout t => rfl
  | interrupt => rfl
  | message msg sigs =>
    by_cases hlog : RSMImplementation.logMessage codec (.message msg sigs) = true
    · rw [RSMRootFused.sameEvent_spec codec (.message msg sigs) hlog]
    · have hlog' : RSMImplementation.logMessage codec (.message msg sigs) = false := by
        simpa using hlog
      have hev : ProgramBuilderSum2Example.eventFor (SumCodec2Example.codec2 codec).dec 1
          (ProgramBuilderSum2Example.eventFor codec.dec 2 (.message msg sigs)) =
          .interrupt := by
        simp only [RSMImplementation.logMessage] at hlog'
        simp only [ProgramBuilderSum2Example.eventFor, SumCodec2Example.codec2,
          SumCodec2.codec2, SumCodec2.decode2]
        cases hcd : codec.dec msg with
        | none => rfl
        | some v =>
          rw [hcd] at hlog'
          rcases v with v | (w | x) <;> simp_all [ProgramBuilderSum2.tagOf]
      have hd1 : (SumCodec2Example.codec1 (SumCodec2Example.codec2 codec)).dec msg =
          none := by
        simp only [RSMImplementation.logMessage] at hlog'
        simp only [SumCodec2Example.codec1, SumCodec2Example.codec2, SumCodec2.codec1,
          SumCodec2.codec2, SumCodec2.decode1, SumCodec2.decode2]
        cases hcd : codec.dec msg with
        | none => rfl
        | some v =>
          rw [hcd] at hlog'
          rcases v with v | (w | x) <;> simp_all
      rw [hev]
      simp only [RSMRootFused.contextS, hlog', ReplicaImplementation.results,
        ReplicaImplementation.snapshot, ReplicaImplementation.cmds,
        ReplicaImplementation.install, Bool.false_eq_true, ↓reduceIte, RSMRootFused.lsQuery]
      rw [epoch_leavesK A init0 wf _ n sys _ (fun m s h => by
            injection h with h1 h2; subst h1; exact hd1),
        epoch_leavesK A init0 wf _ n sys .interrupt (fun m s h => Event.noConfusion h)]
      rfl

def coreEncs (e : Codec.Encoder (ReplicatedLogServiceAPI.Message3 (Nat ×
      JoinProgram3.U3 PreprepareImplementation.Message
        EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message))
      Codec.BytesT) :
    Codec.Encoder LogManagerAPI.Message Codec.BytesT ×
      Codec.Encoder CoreReqAPI.Message Codec.BytesT :=
  let ec := SumCodec2.encode2 (SumCodec2.encode1 e)
  (SumCodec2.encode1 ec, SumCodec2.encode2 ec)

@[inline]
def coreQueryE {E L : Type}
    (s : Codec.Encoder LogManagerAPI.Message Codec.BytesT ×
      Codec.Encoder CoreReqAPI.Message Codec.BytesT)
    (cd : Codec.Bytes RSMCore.Message) (n : RSMCore.Node)
    (i : ProgramQuery.Input L) :
    JoinProgram2Sum.X2 LogManagerAPI.Query CoreReqAPI.Query :=
  let cs : Codec.Bytes LogManagerAPI.Message × Codec.Bytes CoreReqAPI.Message :=
    match i.evt with
    | .message msg _ =>
      let u := cd.dec msg
      (QueryShare.spec1E s.1 cd msg (match u with | some (.first v) => some v | _ => none),
        QueryShare.spec2E s.2 cd msg (match u with | some (.second v) => some v | _ => none))
    | _ => (QueryShare.codec1E s.1 cd, QueryShare.codec2E s.2 cd)
  { first := LogManagerImplementation.interface cs.1 n.1 i,
    second := CoreReqImplementation.interfaceD cs.2 n.2 i }

theorem coreQueryE_eq {E L : Type} (cd : Codec.Bytes RSMCore.Message)
    (n : RSMCore.Node) (i : ProgramQuery.Input L) :
    coreQueryE (E := E) (SumCodec2.encode1 cd.enc, SumCodec2.encode2 cd.enc) cd n i =
      coreQueryI (E := E) cd n i := by
  obtain ⟨sys, evt⟩ := i
  cases evt <;> rfl

@[inline]
def kidsQueryE {PPl NL PPe NE NE' E Ml Cl Me Ce L Kl Ke : Type}
    (_lp : QueryShare.LeafK PPl NL E Ml Cl L LogAPI.Query Kl)
    (epx : QueryShare.LeafK PPe NE E (Nat × Me) Ce L
      EpochMultiviewImplementation.Query Ke)
    (vF : QueryShare.K1L Ke (Nat × Me) NE' → Nat → Bool)
    (lQ : Kl → LogAPI.Query)
    (s : Codec.Encoder LogManagerAPI.Message Codec.BytesT ×
      Codec.Encoder CoreReqAPI.Message Codec.BytesT)
    (k : KidsK Kl (QueryShare.K1L Ke (Nat × Me) NE') Ml (Nat × Me) L) :
    ReplicatedLogServiceAPI.QueryJ :=
  { first := { first := lQ k.k1.k1,
               second := coreQueryE (E := E) s k.k1.k2.c k.k1.k2.n k.k1.k2.i },
    second := EpochMultiviewImplementation.interfaceV k.k2.cd
      k.k2.evt (epx.c.qOf k.k2.k) (vF k.k2) }

theorem kidsQueryE_leavesK {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    let lk := leavesK (Env := Env) (LazySig := LazySig) A init0
    ∀ e cd n i, cd.enc = e →
      kidsQueryE lk.2.2.1 lk.2.2.2.1
          (fun k2 => EpochMultiviewImplementation.votedAt k2.n) LogReaders.logQ
          (coreEncs e) (lk.1.c.q cd n i) = lk.1.c.qOf (lk.1.c.q cd n i) := by
  intro lk e cd n i he
  subst he
  refine Eq.trans ?_ (kidsQuery_eq A init0 cd n i)
  rw [kidsQuery_eq_impl]
  have hc : ((lk.1.c.q cd n i).k1.k2.c).enc =
      SumCodec2.encode2 (SumCodec2.encode1 cd.enc) := by
    obtain ⟨sys, evt⟩ := i
    cases evt <;> rfl
  simp only [kidsQueryE, kidsQueryImpl, coreEncs, ← hc, coreQueryE_eq]
  rfl

@[inline] def lmHandleR {Env LazySig : Type} (r : RSMRootFused.LedgerR)
    (codec : Codec.Bytes LogManagerImplementation.Message) :
    Runtime.Handler LogManagerImplementation.Node Env LogManagerAPI.Context LazySig :=
  fun node rt0 =>
    let rt := rt0.atNodes node.params.dir
    match rt.evt with
    | .timeout _ => LogManagerImplementation.handleHelper codec node rt
    | _ => LogManagerImplementation.messageStep codec node rt
        (match r with
         | some x => x.1
         | none => (ExecutionLedger.step rt.ctx.wellformed node.params.issuers
             node.params.period node.ledger rt.ctx.record rt.ctx.run).1)

derive_route lmCountR {Env LazySig : Type} (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig)
    (d : Runtime.Directory.Indexed) :
    LogManagerImplementation.count codec node (rt.atNodes d)
  using [LogManagerImplementation.count, LogManagerImplementation.countedVote,
    Runtime.Input.atNodes_evt, Runtime.Input.atNodes_env, Runtime.Input.atNodes_ctx,
    Runtime.Input.atNodes_sys, Runtime.Procedures.atNodes_clock,
    Runtime.Procedures.atNodes_verify, Runtime.Procedures.atNodes_transmit,
    Runtime.Procedures.atNodes_hash, Runtime.Procedures.atNodes_sign]
  absent [Runtime.Input.atNodes, Runtime.Procedures.atNodes] inline

derive_route lmAnswerR {Env LazySig : Type} (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig)
    (d : Runtime.Directory.Indexed) (now : Runtime.Time) :
    LogManagerImplementation.answer codec node (rt.atNodes d) now
  using [LogManagerImplementation.answer, LogManagerImplementation.answerStable_atNodes,
    Runtime.Input.atNodes_evt, Runtime.Input.atNodes_env, Runtime.Input.atNodes_ctx,
    Runtime.Input.atNodes_sys, Runtime.Procedures.atNodes_clock,
    Runtime.Procedures.atNodes_verify, Runtime.Procedures.atNodes_transmit,
    Runtime.Procedures.atNodes_hash, Runtime.Procedures.atNodes_sign]
  absent [Runtime.Input.atNodes, Runtime.Procedures.atNodes] inline

derive_route lmStaleR {Env LazySig : Type} (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig)
    (d : Runtime.Directory.Indexed) (env : Env) (now : Runtime.Time) :
    LogManagerImplementation.answerStaleVote codec node (rt.atNodes d) env now
  using [LogManagerImplementation.answerStaleVote, LogManagerImplementation.answerStable_atNodes,
    Runtime.Input.atNodes_evt, Runtime.Input.atNodes_env, Runtime.Input.atNodes_ctx,
    Runtime.Input.atNodes_sys, Runtime.Procedures.atNodes_clock,
    Runtime.Procedures.atNodes_verify, Runtime.Procedures.atNodes_transmit,
    Runtime.Procedures.atNodes_hash, Runtime.Procedures.atNodes_sign]
  absent [Runtime.Input.atNodes, Runtime.Procedures.atNodes] inline

derive_route lmFetchR {Env LazySig : Type} (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig)
    (d : Runtime.Directory.Indexed) (env : Env) :
    LogManagerImplementation.fetchFromVoter codec node (rt.atNodes d) env
  using [LogManagerImplementation.fetchFromVoter,
    Runtime.Input.atNodes_evt, Runtime.Input.atNodes_env, Runtime.Input.atNodes_ctx,
    Runtime.Input.atNodes_sys, Runtime.Procedures.atNodes_clock,
    Runtime.Procedures.atNodes_verify, Runtime.Procedures.atNodes_transmit,
    Runtime.Procedures.atNodes_hash, Runtime.Procedures.atNodes_sign]
  absent [Runtime.Input.atNodes, Runtime.Procedures.atNodes] inline

derive_route lmSnapR {Env LazySig : Type} (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig)
    (d : Runtime.Directory.Indexed) (env : Env) (before : ExecutionLedger.Ledger) :
    LogManagerImplementation.snapshot codec node (rt.atNodes d) env before
  using [LogManagerImplementation.snapshot, LogManagerImplementation.transmitVoteD_atNodes,
    Runtime.Input.atNodes_evt, Runtime.Input.atNodes_env, Runtime.Input.atNodes_ctx,
    Runtime.Input.atNodes_sys, Runtime.Procedures.atNodes_clock,
    Runtime.Procedures.atNodes_verify, Runtime.Procedures.atNodes_transmit,
    Runtime.Procedures.atNodes_hash, Runtime.Procedures.atNodes_sign]
  absent [Runtime.Input.atNodes, Runtime.Procedures.atNodes] inline

theorem lmCountR_at {Env LazySig : Type} (codec) (node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig) (d) :
    LogManagerImplementation.count codec node (rt.atNodes d) = lmCountR codec node rt d := lmCountR.eq ..
theorem lmAnswerR_at {Env LazySig : Type} (codec) (node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig) (d) (now) :
    LogManagerImplementation.answer codec node (rt.atNodes d) now = lmAnswerR codec node rt d now := lmAnswerR.eq ..
theorem lmStaleR_at {Env LazySig : Type} (codec) (node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig) (d) (env) (now) :
    LogManagerImplementation.answerStaleVote codec node (rt.atNodes d) env now = lmStaleR codec node rt d env now := lmStaleR.eq ..
theorem lmFetchR_at {Env LazySig : Type} (codec) (node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig) (d) (env) :
    LogManagerImplementation.fetchFromVoter codec node (rt.atNodes d) env = lmFetchR codec node rt d env := lmFetchR.eq ..
theorem lmSnapR_at {Env LazySig : Type} (codec) (node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig) (d) (env) (before) :
    LogManagerImplementation.snapshot codec node (rt.atNodes d) env before = lmSnapR codec node rt d env before := lmSnapR.eq ..

derive_route lmMsgR {Env LazySig : Type} (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig)
    (ledger : ExecutionLedger.Ledger) :
    LogManagerImplementation.messageStep codec node (rt.atNodes node.params.dir) ledger
  using [LogManagerImplementation.messageStep, lmCountR_at, lmAnswerR_at, lmStaleR_at, lmFetchR_at, lmSnapR_at,
    LogManagerImplementation.stabilize, LogManagerImplementation.checkStable_atNodes,
    Runtime.Input.atNodes_evt, Runtime.Input.atNodes_env, Runtime.Input.atNodes_ctx,
    Runtime.Input.atNodes_sys, Runtime.Procedures.atNodes_clock,
    Runtime.Procedures.atNodes_verify, Runtime.Procedures.atNodes_transmit,
    Runtime.Procedures.atNodes_hash, Runtime.Procedures.atNodes_sign]
  absent [Runtime.Input.atNodes, Runtime.Procedures.atNodes] inline

@[inline] def lmHandleRR {Env LazySig : Type} (r : RSMRootFused.LedgerR)
    (codec : Codec.Bytes LogManagerImplementation.Message) :
    Runtime.Handler LogManagerImplementation.Node Env LogManagerAPI.Context LazySig :=
  fun node rt0 =>
    match rt0.evt with
    | .timeout _ => LogManagerImplementation.handleHelperR codec node rt0 node.params.dir
    | _ => lmMsgR codec node rt0
        (match r with
         | some x => x.1
         | none => (ExecutionLedger.step rt0.ctx.wellformed node.params.issuers
             node.params.period node.ledger rt0.ctx.record rt0.ctx.run).1)

@[csimp] theorem lmHandleR_eq_RR : @lmHandleR = @lmHandleRR := by
  funext Env LazySig r codec node rt0
  obtain ⟨sys, env, ctx, evt⟩ := rt0
  cases evt
  · exact (lmMsgR.eq ..).trans rfl
  · rfl
  · exact (lmMsgR.eq ..).trans rfl

def coreHR {Env LazySig : Type}
    (pLM : Codec.Bytes LogManagerImplementation.Message)
    (pCR : Codec.Bytes CoreReqImplementation.Message)
    (cd : Codec.Bytes RSMCore.Message) (n : RSMCore.Node)
    (inp : Runtime.Input Env (JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context) LazySig)
    (_ok : Option (QueryShare.KL RSMCore.Message RSMCore.Node LazySig)) (r : RSMRootFused.LedgerR) :
    RSMCore.Node × Env :=
  QueryShare.handle2P pLM pCR (fun c n i => lmHandleR r c n i)
    (CoreReqImplementation.leaf (Env := Env) (LazySig := LazySig)).handle cd n inp

def midHR {Env LazySig NL ML KL : Type}
    (pLog : Codec.Bytes ML) (pCore : Codec.Bytes RSMCore.Message)
    (pLM : Codec.Bytes LogManagerImplementation.Message)
    (pCR : Codec.Bytes CoreReqImplementation.Message)
    (lw : QueryShare.Compiled NL Env ML LogAPI.Context LazySig LogAPI.Query KL)
    (cd : Codec.Bytes (JoinProgram2Sum.U2 ML RSMCore.Message)) (n : NL × RSMCore.Node)
    (inp : Runtime.Input Env (JoinProgram2Sum.X2 LogAPI.Context
      (JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)) LazySig)
    (ok : Option (QueryShare.K2 KL (QueryShare.KL RSMCore.Message RSMCore.Node LazySig) ML
      RSMCore.Message)) (r : RSMRootFused.LedgerR) :
    (NL × RSMCore.Node) × Env :=
  (QueryShare.fold2CP pLog pCore lw
    { QueryShare.lazyFold2P pLM pCR (LogManagerImplementation.leaf (Env := Env) (LazySig := LazySig))
        (CoreReqImplementation.leaf (Env := Env) (LazySig := LazySig)) with
      h := fun c n i o => coreHR pLM pCR c n i o r }).h cd n inp ok

def kidsHR {Env LazySig NL ML KL NE ME CE QE KE : Type}
    (pLC : Codec.Bytes (JoinProgram2Sum.U2 ML RSMCore.Message)) (pE : Codec.Bytes ME)
    (pLog : Codec.Bytes ML) (pCore : Codec.Bytes RSMCore.Message)
    (pLM : Codec.Bytes LogManagerImplementation.Message)
    (pCR : Codec.Bytes CoreReqImplementation.Message)
    (lw : QueryShare.Compiled NL Env ML LogAPI.Context LazySig LogAPI.Query KL)
    (ew : QueryShare.Compiled NE Env ME CE LazySig QE KE)
    (cd : Codec.Bytes (JoinProgram2Sum.U2 (JoinProgram2Sum.U2 ML RSMCore.Message) ME))
    (n : (NL × RSMCore.Node) × NE)
    (inp : Runtime.Input Env (JoinProgram2Sum.X2 (JoinProgram2Sum.X2 LogAPI.Context
      (JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)) CE) LazySig)
    (ok : Option (QueryShare.K2 (QueryShare.K2 KL (QueryShare.KL RSMCore.Message RSMCore.Node
      LazySig) ML RSMCore.Message) KE (JoinProgram2Sum.U2 ML RSMCore.Message) ME))
    (r : RSMRootFused.LedgerR) :
    ((NL × RSMCore.Node) × NE) × Env :=
  (QueryShare.fold2CP pLC pE
    { QueryShare.fold2CP pLog pCore lw
        (QueryShare.lazyFold2P pLM pCR (LogManagerImplementation.leaf (Env := Env) (LazySig := LazySig))
          (CoreReqImplementation.leaf (Env := Env) (LazySig := LazySig))) with
      h := fun c n i o => midHR pLog pCore pLM pCR lw c n i o r }
    ew).h cd n inp ok

@[inline] def spkLog (s : Nat) (msg : Runtime.Message) (r : Option (Nat × LogReaders.RMsg)) :
    Codec.Bytes (Nat × LogReaders.RMsg) :=
  DecAt.specK (rootCodec.pos_1_0_0_0_k s) (rootCodec.enc_1_0_0_0_k s) msg r

@[inline] def spkSlot (s v : Nat) (msg : Runtime.Message) (r : Option LogReaders.RMsg) :
    Codec.Bytes LogReaders.RMsg :=
  DecAt.specK (rootCodec.pos_1_0_0_0_k_k s v) (rootCodec.enc_1_0_0_0_k_k s v) msg r

@[inline] def specKD (g : DecAt.Dec PreprepareImplementation.Message)
    (e : DecAt.Enc PreprepareImplementation.Message) (msg : Runtime.Message)
    (r : Option PreprepareImplementation.Message) (h : Runtime.Hasher) :
    Codec.Bytes PreprepareImplementation.Message :=
  match r with
  | some (.proposal pay0) =>
    let d0 := Thunk.mk fun _ => h pay0
    let t := Thunk.mk fun _ => e (ByteArray.emptyWithCapacity 64) (.rawDigest d0.get)
    { enc := fun m => match m with
        | .rawDigest d =>
          if ProgramBuilder.sameBytes d d0.get then t.get
          else e (ByteArray.emptyWithCapacity 64) m
        | m => e (ByteArray.emptyWithCapacity 64) m,
      dec := (DecAt.specK g e msg r).dec }
  | _ => DecAt.specK g e msg r

theorem specKD_eq (g : DecAt.Dec PreprepareImplementation.Message)
    (e : DecAt.Enc PreprepareImplementation.Message) (msg : Runtime.Message)
    (r : Option PreprepareImplementation.Message) (h : Runtime.Hasher) :
    specKD g e msg r h = DecAt.specK g e msg r := by
  unfold specKD
  split
  · simp only [DecAt.specK]
    congr 1
    funext m
    cases m with
    | proposal p => rfl
    | rawDigest d =>
      simp only
      split
      · next hs =>
        rw [(ProgramBuilder.sameBytes_iff _ _).mp hs]
        rfl
      · rfl
  · rfl

@[inline] def roundCP {Env LazySig : Type} (s v : Nat) :
    QueryShare.Compiled (LogReaders.RNode LazySig) Env LogReaders.RMsg
      EphemeralBroadcastAPI.Context LazySig EphemeralBroadcastAPI.Query
      (LogReaders.RK LazySig) :=
  { q := fun cd n i =>
      match i.evt with
      | .message msg _ =>
        let r := cd.dec msg
        { cd := cd,
          c1 := specKD (rootCodec.pos_1_0_0_0_k_k_0 s v)
            (rootCodec.enc_1_0_0_0_k_k_0 s v) msg
            (match r with | some (.preprepare x) => some x | _ => none) i.sys.hash,
          c2 := DecAt.specK (rootCodec.pos_1_0_0_0_k_k_1 s v)
            (rootCodec.enc_1_0_0_0_k_k_1 s v) msg
            (match r with | some (.prepare x) => some x | _ => none),
          c3 := DecAt.specK (rootCodec.pos_1_0_0_0_k_k_2 s v)
            (rootCodec.enc_1_0_0_0_k_k_2 s v) msg
            (match r with | some (.commit x) => some x | _ => none),
          n := n, i := i }
      | _ => (LogReaders.roundC (Env := Env)).q cd n i,
    qOf := (LogReaders.roundC (Env := Env)).qOf,
    h := (LogReaders.roundC (Env := Env)).h }

def lwP {Env LazySig : Type} :=
  let ebp := LogReaders.roundK (Env := Env) (LazySig := LazySig)
  let spre := fun (n : LogReaders.RNode LazySig) => n.1.1.send.isNone && n.1.1.recv.isNone
  let smx := QueryShare.foldNatPK ebp
    (SlotMultiviewImplementation.pp0 ebp.leaf.pp0)
    SlotMultiviewImplementation.pp spre
    (slotPre (Env := Env) (LazySig := LazySig))
  let sme := ProgramBuilder.Edge.mk
    (SlotMultiviewImplementation.pp0 ebp.leaf.pp0) Function_.identity
    SlotMultiviewImplementation.context SlotMultiviewImplementation.interfaceRaw
  let smp := QueryShare.fold1LazyK smx sme
  let le := ProgramBuilder.Edge.mk (LogImplementation.pp0 smp.leaf.pp0)
      Function_.identity LogImplementation.context
        LogImplementation.interfaceRaw
  QueryShare.withStillC (QueryShare.fold1NoQLazyC
    (QueryShare.foldNatTCP spkLog smp.c
      (fun s => QueryShare.fold1LazyCI (QueryShare.foldNatCP (spkSlot s) ebp.c
        (fun v => roundCP s v) ebp.leaf.init ebp.leaf.empty spre ebp.leaf.iface
        SlotMultiviewImplementation.pp) sme)
      smp.leaf.init smp.leaf.empty (fun n => n.knode.size == 0) smp.leaf.iface
      LogImplementation.pp (keepSlot (Env := Env)) (dropSlot (Env := Env)))
    le (fun _ evt ctx => LogImplementation.contextOf evt ctx)) (logStill (Env := Env))

section KeyedSpecs
variable (A : ReplicationServiceAPI.App)
  [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) (c : Codec.Bytes RootMsg)

include A init0 in
theorem posLog_eq : SumCodec2.codec1 (SumCodec2.codec1 (SumCodec2.codec1
    (SumCodec2.codec2 (DecAt.codecOfE c rootDec rootEnc)))) =
      posLog (DecAt.codecOfE c rootDec rootEnc).enc :=
  DecAt.posCodec_eq (rootCodec.pos_1_0_0_0_root A init0 c) rfl

include A init0 in
theorem specR_LogK (s : Nat) : DecAt.Spec (JoinProgram.codecAt
    (posLog (DecAt.codecOfE c rootDec rootEnc).enc) s) (rootCodec.pos_1_0_0_0_k s) := by
  rw [← posLog_eq A init0 c, rootP_eq (Env := Unit) (LazySig := Unit) A init0 c]
  exact rootCodec.pos_1_0_0_0_k_spec (Env := Unit) (LazySig := Unit) A init0 s

include A init0 in
theorem especR_LogK (s : Nat) : DecAt.ESpec (JoinProgram.codecAt
    (posLog (DecAt.codecOfE c rootDec rootEnc).enc) s) (rootCodec.enc_1_0_0_0_k s) := by
  rw [← posLog_eq A init0 c, rootP_eq (Env := Unit) (LazySig := Unit) A init0 c]
  exact rootCodec.enc_1_0_0_0_k_spec (Env := Unit) (LazySig := Unit) A init0 s

include A init0 in
theorem specR_SlotK (s v : Nat) : DecAt.Spec (JoinProgram.codecAt (JoinProgram.codecAt
    (posLog (DecAt.codecOfE c rootDec rootEnc).enc) s) v) (rootCodec.pos_1_0_0_0_k_k s v) := by
  rw [← posLog_eq A init0 c, rootP_eq (Env := Unit) (LazySig := Unit) A init0 c]
  exact rootCodec.pos_1_0_0_0_k_k_spec (Env := Unit) (LazySig := Unit) A init0 s v

include A init0 in
theorem especR_SlotK (s v : Nat) : DecAt.ESpec (JoinProgram.codecAt (JoinProgram.codecAt
    (posLog (DecAt.codecOfE c rootDec rootEnc).enc) s) v) (rootCodec.enc_1_0_0_0_k_k s v) := by
  rw [← posLog_eq A init0 c, rootP_eq (Env := Unit) (LazySig := Unit) A init0 c]
  exact rootCodec.enc_1_0_0_0_k_k_spec (Env := Unit) (LazySig := Unit) A init0 s v

include A init0 in
theorem specR_RndK0 (s v : Nat) : DecAt.Spec (SumCodec3.codec1 (JoinProgram.codecAt
    (JoinProgram.codecAt (posLog (DecAt.codecOfE c rootDec rootEnc).enc) s) v))
    (rootCodec.pos_1_0_0_0_k_k_0 s v) := by
  rw [← posLog_eq A init0 c, rootP_eq (Env := Unit) (LazySig := Unit) A init0 c]
  exact rootCodec.pos_1_0_0_0_k_k_0_spec (Env := Unit) (LazySig := Unit) A init0 s v

include A init0 in
theorem especR_RndK0 (s v : Nat) : DecAt.ESpec (SumCodec3.codec1 (JoinProgram.codecAt
    (JoinProgram.codecAt (posLog (DecAt.codecOfE c rootDec rootEnc).enc) s) v))
    (rootCodec.enc_1_0_0_0_k_k_0 s v) := by
  rw [← posLog_eq A init0 c, rootP_eq (Env := Unit) (LazySig := Unit) A init0 c]
  exact rootCodec.enc_1_0_0_0_k_k_0_spec (Env := Unit) (LazySig := Unit) A init0 s v

include A init0 in
theorem specR_RndK1 (s v : Nat) : DecAt.Spec (SumCodec3.codec2 (JoinProgram.codecAt
    (JoinProgram.codecAt (posLog (DecAt.codecOfE c rootDec rootEnc).enc) s) v))
    (rootCodec.pos_1_0_0_0_k_k_1 s v) := by
  rw [← posLog_eq A init0 c, rootP_eq (Env := Unit) (LazySig := Unit) A init0 c]
  exact rootCodec.pos_1_0_0_0_k_k_1_spec (Env := Unit) (LazySig := Unit) A init0 s v

include A init0 in
theorem especR_RndK1 (s v : Nat) : DecAt.ESpec (SumCodec3.codec2 (JoinProgram.codecAt
    (JoinProgram.codecAt (posLog (DecAt.codecOfE c rootDec rootEnc).enc) s) v))
    (rootCodec.enc_1_0_0_0_k_k_1 s v) := by
  rw [← posLog_eq A init0 c, rootP_eq (Env := Unit) (LazySig := Unit) A init0 c]
  exact rootCodec.enc_1_0_0_0_k_k_1_spec (Env := Unit) (LazySig := Unit) A init0 s v

include A init0 in
theorem specR_RndK2 (s v : Nat) : DecAt.Spec (SumCodec3.codec3 (JoinProgram.codecAt
    (JoinProgram.codecAt (posLog (DecAt.codecOfE c rootDec rootEnc).enc) s) v))
    (rootCodec.pos_1_0_0_0_k_k_2 s v) := by
  rw [← posLog_eq A init0 c, rootP_eq (Env := Unit) (LazySig := Unit) A init0 c]
  exact rootCodec.pos_1_0_0_0_k_k_2_spec (Env := Unit) (LazySig := Unit) A init0 s v

include A init0 in
theorem especR_RndK2 (s v : Nat) : DecAt.ESpec (SumCodec3.codec3 (JoinProgram.codecAt
    (JoinProgram.codecAt (posLog (DecAt.codecOfE c rootDec rootEnc).enc) s) v))
    (rootCodec.enc_1_0_0_0_k_k_2 s v) := by
  rw [← posLog_eq A init0 c, rootP_eq (Env := Unit) (LazySig := Unit) A init0 c]
  exact rootCodec.enc_1_0_0_0_k_k_2_spec (Env := Unit) (LazySig := Unit) A init0 s v

include A init0 in
theorem roundCP_agrees {Env LazySig : Type} (s v : Nat) :
    QueryShare.AgreesPS (JoinProgram.codecAt (JoinProgram.codecAt
      (posLog (DecAt.codecOfE c rootDec rootEnc).enc) s) v)
      (LogReaders.roundC (Env := Env) (LazySig := LazySig)) (roundCP s v) := by
  refine ⟨?_, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  funext n i
  obtain ⟨sys, evt⟩ := i
  cases evt with
  | message msg sigs =>
    simp only [roundCP, LogReaders.roundC, specKD_eq]
    rw [DecAt.specK_eq (specR_RndK0 A init0 c s v) (especR_RndK0 A init0 c s v),
      DecAt.specK_eq (specR_RndK1 A init0 c s v) (especR_RndK1 A init0 c s v),
      DecAt.specK_eq (specR_RndK2 A init0 c s v) (especR_RndK2 A init0 c s v)]
    congr 1 <;> refine ProgramBuilder.specOf_eq _ _ _ ?_ <;>
      simp only [SumCodec3.codec1, SumCodec3.codec2, SumCodec3.codec3,
        AbstractProtocol3.decode1, AbstractProtocol3.decode2, AbstractProtocol3.decode3] <;>
      rcases (JoinProgram.codecAt (JoinProgram.codecAt
        (posLog (DecAt.codecOfE c rootDec rootEnc).enc) s) v).dec msg with _ | (x | x | x) <;> rfl
  | interrupt => rfl
  | timeout t => rfl

end KeyedSpecs

theorem lwP_agrees {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (c : Codec.Bytes RootMsg) :
    QueryShare.AgreesPS (posLog (DecAt.codecOfE c rootDec rootEnc).enc)
      (leavesK (Env := Env) (LazySig := LazySig) A init0).2.2.1.c
      (lwP (Env := Env) (LazySig := LazySig)) :=
  QueryShare.agreesPS_withStill _ (QueryShare.agreesPS_fold1NoQLazy _ _
    (QueryShare.agreesPS_foldNatT _ _ _ _ _ _ _ _
      (fun s msg r => DecAt.specK_eq (specR_LogK A init0 c s) (especR_LogK A init0 c s) msg r)
      (fun s => QueryShare.agreesPS_fold1Lazy _
        (QueryShare.agreesPS_foldNat _ _ _ _ _ _
          (fun v msg r => DecAt.specK_eq (specR_SlotK A init0 c s v)
            (especR_SlotK A init0 c s v) msg r)
          (fun v => roundCP_agrees A init0 c s v)))))

theorem lwP_h_idle {Env LazySig : Type} cd n (sys : Runtime.Procedures Env LazySig) (env : Env)
    (ctx : LogAPI.Context) ok (h : ctx.proposals () = []) :
    (lwP (Env := Env) (LazySig := LazySig)).h cd n ⟨sys, env, ctx, .interrupt⟩ ok = (n, env) := by
  have hs : LogImplementation.slots (ctx.proposals ()) = [] := by rw [h]; rfl
  simp only [lwP, QueryShare.withStillC, QueryShare.fold1NoQLazyC, QueryShare.foldNatTCP,
    QueryShare.foldNatTC, QueryShare.foldNatC, QueryShare.withCtx, LogImplementation.contextOf, hs,
    QueryShare.handleIterNatD]
  rfl

@[inline] def lwPI {Env LazySig : Type} cd n (sys : Runtime.Procedures Env LazySig) (env : Env)
    (ctx : LogAPI.Context) ok :=
  match ctx.proposals () with
  | [] => (n, env)
  | _ => (lwP (Env := Env) (LazySig := LazySig)).h cd n ⟨sys, env, ctx, .interrupt⟩ ok

theorem lwP_h_int {Env LazySig : Type} cd n (sys : Runtime.Procedures Env LazySig) (env : Env)
    (ctx : LogAPI.Context) ok :
    (lwP (Env := Env) (LazySig := LazySig)).h cd n ⟨sys, env, ctx, .interrupt⟩ ok =
      lwPI cd n sys env ctx ok := by
  unfold lwPI
  split
  · next h => exact lwP_h_idle cd n sys env ctx ok h
  · rfl

theorem epochs_h_idle {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) cd n
    (sys : Runtime.Procedures Env LazySig) (env : Env) (ctx : EpochMultiviewAPI.Context) ok
    (h : ctx.wake () = none) :
    (leavesK (Env := Env) (LazySig := LazySig) A init0).2.2.2.2.c.h cd n
      ⟨sys, env, ctx, .interrupt⟩ ok = (n, env) := by
  have hi : EpochMultiviewImplementation.contextIter .interrupt ctx = [] := by
    simp [EpochMultiviewImplementation.contextIter, h]
  simp only [leavesK, QueryShare.fold1NoQLazyNatK, QueryShare.fold1NoQLazyNatC, hi,
    QueryShare.handleIterNatD]
  rfl

@[inline] def epI {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) cd n
    (sys : Runtime.Procedures Env LazySig) (env : Env) (ctx : EpochMultiviewAPI.Context) ok :=
  match ctx.wake () with
  | none => (n, env)
  | some _ => (leavesK (Env := Env) (LazySig := LazySig) A init0).2.2.2.2.c.h cd n
      ⟨sys, env, ctx, .interrupt⟩ ok

theorem epochs_h_int {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) cd n
    (sys : Runtime.Procedures Env LazySig) (env : Env) (ctx : EpochMultiviewAPI.Context) ok :
    (leavesK (Env := Env) (LazySig := LazySig) A init0).2.2.2.2.c.h cd n
      ⟨sys, env, ctx, .interrupt⟩ ok = epI A init0 cd n sys env ctx ok := by
  unfold epI
  split
  · next h => exact epochs_h_idle A init0 cd n sys env ctx ok h
  · rfl

theorem lmHandleR_idle {Env LazySig : Type} (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (sys : Runtime.Procedures Env LazySig) (env : Env)
    (ctx : LogManagerAPI.Context)
    (hf : ctx.fetched = none) (hs : ctx.stable = none) (hr : ctx.record = none)
    (hrun : ctx.run = false) :
    lmHandleR none codec node ⟨sys, env, ctx, .interrupt⟩ = ({ node with awake := true }, env) := by
  simp only [lmHandleR, Runtime.Input.atNodes, LogManagerImplementation.messageStep, hf, hs, hr,
    hrun, ExecutionLedger.step, ExecutionLedger.record, LogManagerImplementation.store,
    LogManagerImplementation.count, LogManagerImplementation.countedVote,
    LogManagerImplementation.answer, LogManagerImplementation.answerStaleVote,
    LogManagerImplementation.fetchFromVoter, LogManagerImplementation.snapshot,
    LogManagerImplementation.stabilize, ExecutionLedger.reaches]
  simp

@[inline] def lmI {Env LazySig : Type} (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (sys : Runtime.Procedures Env LazySig) (env : Env)
    (ctx : LogManagerAPI.Context) : LogManagerImplementation.Node × Env :=
  if ctx.fetched.isNone && ctx.stable.isNone && ctx.record.isNone && !ctx.run then
    if node.awake then (node, env) else ({ node with awake := true }, env)
  else lmHandleR none codec node ⟨sys, env, ctx, .interrupt⟩

theorem lmHandleR_int {Env LazySig : Type} (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (sys : Runtime.Procedures Env LazySig) (env : Env)
    (ctx : LogManagerAPI.Context) :
    lmHandleR none codec node ⟨sys, env, ctx, .interrupt⟩ = lmI codec node sys env ctx := by
  unfold lmI
  split
  · next h =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hf, hs⟩, hr⟩, hrun⟩ := h
    rw [lmHandleR_idle codec node sys env ctx hf hs hr hrun]
    split
    · next ha => cases node; simp_all
    · rfl
  · rfl

@[inline] def twinP {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (e : Codec.Encoder RootMsg Codec.BytesT) :=
  leavesK.positional A init0 (leavesK (Env := Env) (LazySig := LazySig) A init0)
    (posLC e) (posE e) (posLog e) (posCore e) (lwP (Env := Env) (LazySig := LazySig))
    (posLM e) (posCR e)

@[inline] def stagedLH {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (e : Codec.Encoder RootMsg Codec.BytesT) :=
  let t := leavesK (Env := Env) (LazySig := LazySig) A init0
  let pLC := posLC e
  let pE := posE e
  let pLog := posLog e
  let pCore := posCore e
  let pLM := posLM e
  let pCR := posCR e
  let lw := lwP (Env := Env) (LazySig := LazySig)
  let ew := t.2.2.2.2.c
  Memo.Staged.mk fun cd n inp ok (r : RSMRootFused.LedgerR) =>
    kidsHR pLC pE pLog pCore pLM pCR lw ew cd n inp ok r

theorem lmHandleR_eq {Env LazySig : Type} (r : RSMRootFused.LedgerR)
    (codec : Codec.Bytes LogManagerImplementation.Message) (node : LogManagerImplementation.Node)
    (rt : Runtime.Input Env LogManagerAPI.Context LazySig)
    (hr : ∀ x, r = some x → x.1 = LogManagerImplementation.stepped node rt.ctx) :
    lmHandleR r codec node rt = LogManagerImplementation.handle codec node rt := by
  obtain ⟨sys, env, ctx, evt⟩ := rt
  rcases r with _ | ⟨l, cs, ks⟩
  · cases evt <;> rfl
  · have hl := hr _ rfl
    simp only at hl
    subst hl
    cases evt <;> rfl

theorem stagedLH_eq {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    ∀ e cd n inp k (r : RSMRootFused.LedgerR),
      (∀ x, r = some x → x.1 = LogManagerImplementation.stepped n.1.2.1
        inp.ctx.first.second.first) →
      (stagedLH (Env := Env) (LazySig := LazySig) A init0 e).fn cd n inp k r =
        (twinP (Env := Env) (LazySig := LazySig) A init0 e).h cd n inp k := by
  intro e cd n inp k r hr
  refine QueryShare.fold2CP_h_congr1 _ _ _ _ _ _ _ _ _ (fun c i o hi => ?_)
  dsimp only
  unfold midHR
  refine QueryShare.fold2CP_h_congr2 _ _ _ _ _ _ _ _ _ (fun c' i' o' hi' => ?_)
  dsimp only
  unfold coreHR
  refine QueryShare.handle2P_congr1 _ _ _ _ _ _ _ _ (fun c'' i'' hi'' => ?_)
  refine lmHandleR_eq r c'' _ i'' ?_
  rw [hi'', hi', hi]
  exact hr

derive_route intLH {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (e : Codec.Encoder RootMsg Codec.BytesT)
    (cd : Codec.Bytes (ReplicatedLogServiceAPI.Message3 (Nat ×
      JoinProgram3.U3 PreprepareImplementation.Message
        EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message)))
    (n : LogServiceNode LazySig) (inp : Runtime.Input Env ReplicatedLogServiceAPI.ContextJ LazySig)
    (k : _) (h : inp.evt = .interrupt) :
    (stagedLH (Env := Env) (LazySig := LazySig) A init0 e).fn cd n inp (some k) none
  using [h, kidsHR, midHR, coreHR, QueryShare.fold2CP, QueryShare.go2, QueryShare.handle2P,
    lwP_h_int, lmHandleR_int, epochs_h_int]
  absent [kidsHR, midHR, coreHR, QueryShare.fold2CP] minimal inline

derive_route logLH {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (e : Codec.Encoder RootMsg Codec.BytesT)
    (cd : Codec.Bytes (ReplicatedLogServiceAPI.Message3 (Nat ×
      JoinProgram3.U3 PreprepareImplementation.Message
        EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message)))
    (n : LogServiceNode LazySig) (inp : Runtime.Input Env ReplicatedLogServiceAPI.ContextJ LazySig)
    (k : _) (r : RSMRootFused.LedgerR) (msg : Runtime.Message) (sigs : List Signature)
    (u : _) (v : _) (hev : inp.evt = .message msg sigs) (hd : cd.dec msg = some (.first u))
    (hk : (QueryShare.K2.c1 k).dec msg = some (.first v)) :
    (stagedLH (Env := Env) (LazySig := LazySig) A init0 e).fn cd n inp (some k) r
  using [hev, hd, hk, kidsHR, midHR, coreHR, QueryShare.fold2CP, QueryShare.go2,
    QueryShare.handle2P, epochs_h_int]
  refold [hev] absent [kidsHR, midHR, coreHR, QueryShare.fold2CP] minimal inline

theorem logLH_eq {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    ∀ e cd n (inp : Runtime.Input Env ReplicatedLogServiceAPI.ContextJ LazySig) qi r,
      RSMRootFused.routedFF (RSMRootFused.decAt cd inp.evt) = true → qi.evt = inp.evt →
      (stagedLH (Env := Env) (LazySig := LazySig) A init0 e).fn
        cd n inp (some ((twinP (Env := Env) (LazySig := LazySig) A init0 e).q cd n qi)) r =
      logLH A init0 e n inp ((twinP (Env := Env) (LazySig := LazySig) A init0 e).q cd n qi) r := by
  intro e cd n inp qi r h hq
  obtain ⟨sys, env, ctx, evt⟩ := inp
  obtain ⟨qs, qe⟩ := qi
  simp only at hq
  subst hq
  cases qe with
  | message msg sigs =>
    simp only [RSMRootFused.decAt] at h
    rcases hc : cd.dec msg with _ | ((v | v) | v)
    · simp [hc, RSMRootFused.routedFF] at h
    · refine logLH.eq A init0 e cd n _ _ r msg sigs (.first v) v rfl hc ?_
      show (QueryShare.partP1 (posLC e) msg (cd.dec msg)).dec msg = _
      rw [hc]
      exact RSMRootFused.specOf_dec_self _ _ _
    · simp [hc, RSMRootFused.routedFF] at h
    · simp [hc, RSMRootFused.routedFF] at h
  | _ => simp [RSMRootFused.decAt, RSMRootFused.routedFF] at h

theorem twinP_agrees {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (c : Codec.Bytes RootMsg) :
    QueryShare.AgreesP (posLS (DecAt.codecOfE c rootDec rootEnc).enc)
      (leavesK (Env := Env) (LazySig := LazySig) A init0).1.c
      (twinP (Env := Env) (LazySig := LazySig) A init0 (DecAt.codecOfE c rootDec rootEnc).enc) :=
  leavesK.positional_eq A init0 _ _ _ _ _ _ _ _
    (part1_of (rootCodec.pos_1_0_root A init0 c) rfl
      (rootCodec.pos_1_0_0_root A init0 c))
    (part2_of (rootCodec.pos_1_0_root A init0 c) rfl
      (rootCodec.pos_1_0_1_root A init0 c))
    (part1_of (rootCodec.pos_1_0_0_root A init0 c) rfl
      (rootCodec.pos_1_0_0_0_root A init0 c))
    (part2_of (rootCodec.pos_1_0_0_root A init0 c) rfl
      (rootCodec.pos_1_0_0_1_root A init0 c))
    (QueryShare.agreesP_of_PS (lwP_agrees A init0 c))
    (part1_of (rootCodec.pos_1_0_0_1_root A init0 c) rfl
      (rootCodec.pos_1_0_0_1_0_root A init0 c))
    (part2_of (rootCodec.pos_1_0_0_1_root A init0 c) rfl
      (rootCodec.pos_1_0_0_1_1_root A init0 c))

section Final
variable {Env LazySig : Type} (A : ReplicationServiceAPI.App)
  [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) (memo : Bool)
  (node : Node LazySig A.Machine A.Result)
  (input : Runtime.Input Env (ReplicationServiceAPI.Context A.Operation) LazySig)

@[inline]
def buildStepRLXKG : StepBox Env LazySig A.Machine A.Operation A.Result :=
  let lk := leavesK (Env := Env) (LazySig := LazySig) A init0
  stepRLX A init0 lk.1
    (by rw [(leavesK_leaf A init0).1]; exact leaves_mc A init0)
    coreEncs
    (kidsQueryE lk.2.2.1 lk.2.2.2.1
      (fun k2 => EpochMultiviewImplementation.votedAt k2.n) LogReaders.logQ)
    (kidsQueryE_leavesK A init0)
    (ctxAgrees_leavesK A init0 _)
    (twinP A init0) (twinP_agrees A init0) (stagedLH A init0)
    (intLH A init0)
    (logLH A init0) memo

theorem buildStepRLXKG_eq :
    (buildStepRLXKG A init0 memo).fn node input = (buildHandler A init0 node input,
       buildQueries (Env := Env) A init0 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash },
           evt := input.evt }) :=
  have _ := @RSMCore.handle_L
  have _ := @leavesK_eq_hand
  (stepRLX_eq A init0 _ _ _ _ _ (ctxAgrees_leavesK A init0 _) _ (twinP_agrees A init0)
    _ (stagedLH_eq (Env := Env) (LazySig := LazySig) A init0)
    _ (intLH.eq (Env := Env) (LazySig := LazySig) A init0)
    _ (logLH_eq (Env := Env) (LazySig := LazySig) A init0) memo node input).trans
    (buildStepRH_eq A init0 node input)

def buildStepRLXK : StepBox Env LazySig A.Machine A.Operation A.Result :=
  buildStepRLXKG A init0 false

def buildStepRLXKM : StepBox Env LazySig A.Machine A.Operation A.Result :=
  buildStepRLXKG A init0 true

theorem buildStepRLXK_eq :
    (buildStepRLXK A init0).fn node input = (buildHandler A init0 node input,
       buildQueries (Env := Env) A init0 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash },
           evt := input.evt }) :=
  buildStepRLXKG_eq A init0 false node input

theorem buildStepRLXKM_eq :
    (buildStepRLXKM A init0).fn node input = (buildHandler A init0 node input,
       buildQueries (Env := Env) A init0 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash },
           evt := input.evt }) :=
  buildStepRLXKG_eq A init0 true node input

end Final

end RSMMain
