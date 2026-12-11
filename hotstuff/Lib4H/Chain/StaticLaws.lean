import Lib4H.Chain.KeptCtx
import Lib4H.Chain.KeptSent
import Lib4H.Chain.PcommitCovers

open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)

namespace ChainRestriction

structure StaticLaws {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) : Prop where
  refl : InvarCtx.VcertxRefl pcall0 codec
  agree : PhaseAgree.PhasesAgree pcall0 codec
  answers : KeptCtx.VcertxAnswersEarlier pcall0 codec

namespace StaticLawsThms

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))

theorem vcertxRefl_iff :
    InvarCtx.VcertxRefl pcall0 codec ↔ RefExtraFull.VcertxRefl pcall0 codec :=
  Iff.rfl

theorem staticLaws_of_view (h : ViewStaticLaws pcall0) :
    StaticLaws pcall0 codec where
  refl := fun w priv e e' vp hm => h.1 (JoinProgram.codecAt codec w) priv e e' vp hm
  agree := fun w priv c v v' hv => h.2.1 (JoinProgram.codecAt codec w) priv c v v' hv
  answers := fun w priv earlier p c hv =>
    h.2.2 (JoinProgram.codecAt codec w) priv earlier p c hv

theorem invarKept_of_laws (h : StaticLaws pcall0 codec) :
    RefAssemble.InvarKept pcall0 params crypto codec :=
  KeptInvar.invarKept_of pcall0 params crypto codec h.agree
    (KeptSent.pcertsKeptAbsent_of pcall0 params crypto codec h.agree)
    (KeptCtx.entryKept_of pcall0 params crypto codec h.refl h.agree)
    (KeptCtx.payloadKept_of pcall0 params crypto codec h.refl h.agree)
    (KeptCtx.payCheckedKept_of pcall0 params crypto codec h.refl h.agree
      (KeptCtx.payNewKept_of_laws pcall0 params crypto codec h.answers))
    (KeptCtx.heldKept_of pcall0 params crypto codec h.refl h.agree)
    (KeptCtx.sendOkKept_of pcall0 params crypto codec h.refl h.agree)
    (KeptCtx.payloadOkKept_of pcall0 params crypto codec h.refl h.agree)
    (PcommitCovers.coversKept_of pcall0 params crypto codec)

theorem invarKept_of_view : RefAssemble.InvarKept pcall0 params crypto codec :=
  fun st tr q hP => invarKept_of_laws pcall0 params crypto codec
    (staticLaws_of_view pcall0 codec hP.1.2.2.2.2.laws) st tr q hP

end StaticLawsThms

end ChainRestriction
