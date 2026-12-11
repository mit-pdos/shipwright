import Lib4H.Chain.EdgeInvar

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace InvarCtx

def ProposalOkR {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (w : View)
    (pay : ViewProof) (rq : ViewProof) : Prop :=
  ∃ p, HotStuffBlock.decodeProposal pay = some p ∧
    AbstractChain.extendsHighQC w p.block p.highQC = true ∧
    p.block.request = some rq ∧
    privateCheckEntry pcall0 codec (interpretPrivate st) w p.entry = true ∧
    AbstractChain.parentOkAt (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) p.block p.highQC = true

def HeldOk {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ id n w, HonestNode st.nodes id n → (viewNode n w).vproof.isSome = true →
    ∃ rq, ProposalOkR pcall0 codec st w (viewNode n w).vproof.get!.1 rq

def PayloadOk {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ id n w q, HonestNode st.nodes id n → (viewNode n w).payload = some q →
    privateCheckAny pcall0 codec (interpretPrivate st) q.1 = some q.2

def SendOk {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ w e val pay, st.extra w = some e → e.send = some (val, some pay) →
    ∃ p rq, HotStuffBlock.decodeProposal pay = some p ∧
      ProposalOkR pcall0 codec st w pay rq ∧
      val = some (HotStuffBlock.encodeBlock p.block)

end InvarCtx

end ChainRestriction
