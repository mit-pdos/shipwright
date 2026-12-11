import Lib4H.Chain.LiveRelayFresh

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRelayLive

open LiveRelay LiveOpenD LiveOpenA LiveRelayStep LiveRelayFresh

variable {M P Nonce : Type}

theorem arriveLive_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : ArriveLive pcall0 params crypto codec := by
  intro atask st tr qy hN
  have hnf := hN.2.1
  exact hnf.1.2.2.2.2.2

theorem arriveNotLeft_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : ArriveNotLeft pcall0 params crypto codec :=
  arriveNotLeft_of_live pcall0 params crypto codec (arriveLive_holds pcall0 params crypto codec)

theorem arriveFresh_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : ArriveFresh pcall0 params crypto codec :=
  arriveFresh_of pcall0 params crypto codec (arriveNotLeft_holds pcall0 params crypto codec)

theorem arrive_pendingR_final (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : LiveOpenE.ArrNF pcall0 params crypto codec atask st tr qy)
    (hLE : ¬ LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st + 1)) :
    PendingR (nextState pcall0 crypto codec st tr qy) (frontier st + 1) :=
  arrive_pendingR_holds pcall0 params crypto codec
    (arriveNotLeft_holds pcall0 params crypto codec) atask st tr qy hN hLE

end LiveRelayLive

end ChainRestriction
