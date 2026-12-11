import Lib4H.Chain.LiveTask
import Lib4H.Chain.LiveOpenA
import Lib4H.Chain.LiveOpenB
import Lib4H.Chain.LiveOpenC
import Lib4H.Chain.LiveOpenD
import Lib4H.Chain.LiveOpenE
import Lib4H.Chain.LiveOpenF
import Lib4H.Chain.LiveOpenG
import Lib4H.Chain.LiveOpenH
import Lib4H.Chain.LiveOpenI
import Lib4H.Chain.StaticLaws
import Lib4H.Chain.LiveOpenJ
import Lib4H.Chain.LiveOpenK
import Lib4H.Chain.LiveOpenL
import Lib4H.Chain.LiveOpenM

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction
namespace LiveOpenP

variable {M P Nonce : Type}

theorem vstable_next_unentered (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (u : View) (e : AbstractHotStuffView.ExtraState P)
    (he : st.extra u = some e) (hv : e.vstable = true)
    (hun : ∀ d x, HonestNode (stAt st u e).nodes d x →
      x.eproof.isNone = true ∧ x.vcsent = false) :
    VStable (nextState pcall0 crypto codec st tr qy) u := by
  unfold VStable
  cases hb : tr.base with
  | global g =>
    rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb]
    exact ⟨e, he, hv⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb]
    exact KeptInvar.vstable_join_unentered pcall0 crypto codec st
      (rTr crypto codec tr qy) u e he hv hun

theorem vstable_next_unentered' (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (u : View) (e : AbstractHotStuffView.ExtraState P)
    (hlive : LiveViews st) (he : st.extra u = some e) (hv : e.vstable = true)
    (hun : ∀ id n, HonestNode st.nodes id n →
      (viewNode n u).eproof.isNone = true ∧ (viewNode n u).vcsent = false) :
    VStable (nextState pcall0 crypto codec st tr qy) u := by
  refine vstable_next_unentered pcall0 crypto codec st tr qy u e he hv ?_
  intro d x hx
  have hx' : HonestNode (viewNodes st.nodes u) d x := by
    rw [← nodesOverNat_eq hlive u]; exact hx
  obtain ⟨n, hn, rfl⟩ := LiveOpenG.honest_viewNodes hx'
  exact hun d n hn

end LiveOpenP
end ChainRestriction
