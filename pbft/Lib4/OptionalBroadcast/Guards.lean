import Lib4.OptionalBroadcast.Spec
import Framework.HonestNodeProof

open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractOptionalBroadcast

variable {Private Message Nonce : Type}

theorem proxy_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) : proxy pcall crypto st =
      (let client := st.extra.params.client
       let leader := AbstractOptionalBroadcast.leader st.extra.params
         st.nodes.length
       let clientok := decide (client < st.nodes.length) &&
         st.nodes[client]!.isSome
       let leaderok := decide (leader < st.nodes.length) &&
         st.nodes[leader]!.isSome
       { extra := st.extra, size := st.nodes.length, clientok := clientok,
           leaderok := leaderok,
         stable := st.stable, delay := st.delay }) := by
  unfold proxy
  dsimp only
  congr 1 <;>
      (rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true,
        honestNode_iff_guard])

end AbstractOptionalBroadcast
