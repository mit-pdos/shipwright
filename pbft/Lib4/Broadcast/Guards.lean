import Lib4.Broadcast.Spec
import Framework.HonestNodeProof

open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractBroadcast

variable {Private Message Nonce : Type}

theorem proxy_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) : proxy pcall crypto st =
      (let client := st.extra.params.client
       let clientok := decide (client < st.nodes.length) &&
         st.nodes[client]!.isSome
       { extra := st.extra, clientok := clientok, stable := st.stable }) := by
  unfold proxy
  dsimp only
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, honestNode_iff_guard]

end AbstractBroadcast
