import Lib4H.HotStuffLogService.LiveGlue
import Lib4H.HotStuffLogService.ViewsResidue
import Lib4H.HotStuffLogService.StoreFacts
import Lib4H.HotStuffLogService.IndepFacts2

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveViews

open LiveRef LiveGlue
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted
  LiveCommitHit LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue
  JoinFacts StoreFacts

variable {M CS P1 P2 Nonce : Type}

noncomputable def ctaskViews (learn : State P1 P2 → Nat)
    (learnTask : State P1 P2 → ProofBuilder.AbstractTask Task)
    (st : State P1 P2) : ProofBuilder.AbstractTask Task :=
  if 0 < learn st then learnTask st else chainTask (awaitedV3 st)

end LiveViews

end HotStuffLogServiceRestriction
