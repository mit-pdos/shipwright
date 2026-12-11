import Lib4.Top.Proof
import Lib4H.Top.Spec
import Lib4H.Top.Trees

open Classical

namespace HotStuffTopLevel

open ProofBuilderImplementation ProofBuilder.Params

theorem hotstuff_topLevel_proof_from
    (hl : ∀ (Nonce : Type) [Nonempty Nonce] (A : ReplicationServiceAPI.App),
      Codec.Invertible A.opcodec →
      Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec →
      LsEdge Nonce A) :
    HotStuffTopLevelTheorem := by
  intro Nonce _ A init0 h h'
  obtain ⟨PL, OL, ls⟩ := hl Nonce A h h'
  have hok := rsmTree_ok ls init0 h h'
  let rt := rsmTree ls init0
  exact ⟨_, _,
    treeToTopLevel rt RSMMain.Environment RSMMain.checkParameters
      RSMMain.makeRecord (fun d => d.directory.dir)
      (fun d => { init := d.init }),
    rfl, rfl,
    establish_topLevelStatement rt RSMMain.Environment
      RSMMain.checkParameters RSMMain.makeRecord (fun d => d.directory.dir)
      (fun d => { init := d.init }) hok.1
      (fun _ pub _ h _ => ⟨pub, h⟩)
      (fun d honest hd hc => ⟨TopLevel.keyedPublicAt_mask _ _ honest _
          (TopLevel.rsm_makeRecord_keyed d),
        hok.2 _ _ (TopLevel.rsm_makeParameters_implParamsOk d honest hd hc)⟩)
      rfl,
    rfl, rfl, (build_eq_rsmTree ls init0).symm⟩

theorem hotstuff_payments_proof_from
    (hl : ∀ (Nonce : Type) [Nonempty Nonce] (A : ReplicationServiceAPI.App),
      Codec.Invertible A.opcodec →
      Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec →
      LsEdge Nonce A) :
    HotStuffPaymentsTheorem := by
  intro Nonce _ init0 opcodec mcodec rcodec h h'
  let A := PaymentsAPI.app opcodec mcodec rcodec
  obtain ⟨PL, OL, ls⟩ := hl Nonce A (by convert h) (by convert h')
  let rt := rsmTree ls init0
  have hrt : OkFrom RSMZChild.EdgeParamsOk rt :=
    rsmTree_ok ls init0 (by convert h) (by convert h')
  have hst := SimplePaymentsTopLevel.simple_payments_from_service rt hrt.1 rfl
    rfl rfl
  let st := SimplePaymentsTopLevel.simplePaymentsTree rt
  exact ⟨_, _, rt.prog,
    treeToTopLevel st PaymentsMain.Environment
      PaymentsMain.checkParameters PaymentsMain.makeRecord
      (fun d : PaymentsMain.Config RSMMain.PrivConfig =>
          d.service.directory.dir)
      (fun d : PaymentsMain.Config RSMMain.PrivConfig =>
          (d.user, d.service.init)),
    rfl, rfl,
    establish_topLevelStatement st PaymentsMain.Environment
      PaymentsMain.checkParameters PaymentsMain.makeRecord
      (fun d : PaymentsMain.Config RSMMain.PrivConfig =>
          d.service.directory.dir)
      (fun d : PaymentsMain.Config RSMMain.PrivConfig =>
          (d.user, d.service.init)) hst.1
      (fun _ pub _ h _ => ⟨pub, h⟩)
      (fun d honest hd hc => ⟨
        fun i p hp =>
          Prod.ext ((TopLevel.payments_makeParameters_ok d honest).1 i p hp)
            ((TopLevel.payments_makeParameters_ok d honest).2 i p hp),
        SimplePaymentsTopLevel.simplePaymentsTree_impl_of rt
          (TopLevel.payments_makeParameters_implParamsOk d honest hd hc)
          (TopLevel.payments_makeParameters_directoryAt d honest hd hc).1
          (TopLevel.payments_makeParameters_userKnown d honest hd hc)
          (by
            rw [TopLevel.payments_childParams d honest]
            exact hrt.2 _ _ (TopLevel.rsm_makeParameters_implParamsOk
              d.service honest hd
              (by simp only [PaymentsMain.checkParameters, Bool.and_eq_true]
                    at hc
                  exact hc.1)))⟩)
      rfl,
    rfl, rfl, rfl, by convert build_eq_rsmTree ls init0⟩

end HotStuffTopLevel
