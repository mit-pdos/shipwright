import Lib4H.HotStuffLogService.ClientsMarks
import Lib4H.HotStuffLogService.TimelyParams

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace SrcGuardFacts

open ClientsMarks

variable {M CS P1 P2 Nonce : Type}

theorem cl_params_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) :
    (clSt (nextState wf pcall0 crypto codec st tr qy)).extra.params =
      (clSt st).extra.params := by
  show (nextState wf pcall0 crypto codec st tr qy).extra.second.params =
    st.extra.second.params
  rw [JoinStep.cl_extra_eq]

theorem leaderLinked_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (h : LeaderLinked st) :
    LeaderLinked (nextState wf pcall0 crypto codec st tr qy) := by
  unfold LeaderLinked
  rw [cl_params_next, TimelyParams.params_next]
  exact h

theorem leaderLinked_initAt (pcall0 : PrePrivateCall M CS CL P1 P2)
    (cparams : List (Option Parameters3)) {st : State P1 P2}
    (hi : ProofBuilder.InitAt cparams
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Init pcall0 cparams) st)
    (hl : RecordsLinked cparams) (hne : ∃ i c, HonestNode cparams i c) :
    LeaderLinked st := by
  obtain ⟨i, c, hc⟩ := hne
  have a := hi.2.2.1.2.1.1
  have b := hi.2.2.2.1
  simp only [ProofBuilder.Params.PublicAt] at a b
  have ha := a i c.1.1 (by
    rw [ProofBuilder.Params.computeParams0_map, ProofBuilder.Params.computeParams0_map,
      List.map_map, Option.map_comp_map]
    exact _root_.honestNode_map.2 ⟨c, hc, rfl⟩)
  have hb := b i c.2 (by
    rw [ProofBuilder.Params.computeParams1_map]
    exact _root_.honestNode_map.2 ⟨c, hc, rfl⟩)
  unfold LeaderLinked clSt chainSt
  rw [← ha, ← hb]
  exact hl i c hc

def qcNext (q : Option AbstractChainState.QC) : Nat :=
  match q with
  | none => 0
  | some (_, val) => ((HotStuffBlock.blockOfValue val).map fun b => b.height + 1).getD 0

end SrcGuardFacts

end HotStuffLogServiceRestriction
