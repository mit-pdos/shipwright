import Lib4H.Top.ProofFrom
import Lib4H.HotStuffLogService.Edge
import Lib4H.HotStuffLogService.CtxCoversLS
import Lib4H.HotStuffLogService.AcceptPositionL

open Classical

namespace HotStuffTopLevel

open EnumeratedNetwork (Cryptosystem)
open HotStuffLogServiceRestriction (MeasureP proofP proofP_okFor_of TaskCondP)

abbrev LsM := ViewMessage
abbrev LsCS := ChainStateImplementation.Message
abbrev LsP1 := ChainPrivate
abbrev LsP2 := ChainStateRemoveNetwork.Private

structure LsOpenLive (Nonce : Type) (A : ReplicationServiceAPI.App) :
    Type 1 where
  O : Type
  LP : MeasureP LsM LsCS LsP1 LsP2 O
  kept : HotStuffLogServiceRestriction.Assemble.AuxKept (Nonce := Nonce)
    LP.extra (RSMImplementation.wellformed A.opcodec)
  task : ∀ (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes LsMessage)
    (params : List (Option HotStuffLogServiceImplementation.ImplParameters)),
    HotStuffLogServiceImplementation.implParamsOk (crypto.directory addr)
      params →
    TaskCondP LP.withCtx (RSMImplementation.wellformed A.opcodec)
      ((lsJoin Nonce).priv crypto) params crypto codec

noncomputable def lsEdge_of {Nonce : Type} {A : ReplicationServiceAPI.App}
    (h : LsOpenLive Nonce A) : LsEdge Nonce A :=
  ⟨HotStuffLogServiceRestriction.Private LsP1 LsP2, h.O,
    EdgeOkHyp.ofEdgeAt
      (proofP (M := LsM) (CS := LsCS) (P1 := LsP1) (P2 := LsP2)
        (Nonce := Nonce) h.LP.withCtx (RSMImplementation.wellformed A.opcodec))
      rfl rfl rfl rfl rfl rfl rfl
      (fun crypto addr codec params =>
        proofP_okFor_of h.LP.withCtx (RSMImplementation.wellformed A.opcodec)
          ((lsJoin Nonce).priv crypto) crypto addr codec params
          (HotStuffLogServiceRestriction.LiveClosedLS.withCtx_kept h.kept)
          (h.task crypto addr codec params)
          (fun _ => HotStuffLogServiceRestriction.LiveClosedLS.ctxCoversP_withCtx h.LP
            (RSMImplementation.wellformed A.opcodec)
            ((lsJoin Nonce).priv crypto) crypto codec))⟩

noncomputable def lsOpenLive (Nonce : Type) (A : ReplicationServiceAPI.App) :
    LsOpenLive Nonce A :=
  { O := HotStuffLogServiceRestriction.LiveRef.LsPrefix,
    LP := HotStuffLogServiceRestriction.AcceptPositionL.measureL
      (RSMImplementation.wellformed A.opcodec),
    kept := HotStuffLogServiceRestriction.AcceptPositionL.measureL_kept _,
    task := fun crypto _ codec params _ =>
      HotStuffLogServiceRestriction.AcceptPositionL.taskCondP_L _ _ params
        crypto codec }

theorem hotstuff_topLevel_proof : HotStuffTopLevelTheorem :=
  hotstuff_topLevel_proof_from fun N _ A _ _ => lsEdge_of (lsOpenLive N A)

theorem hotstuff_payments_proof : HotStuffPaymentsTheorem :=
  hotstuff_payments_proof_from fun N _ A _ _ => lsEdge_of (lsOpenLive N A)

end HotStuffTopLevel
