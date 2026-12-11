import Framework.Netaux.NodeNetwork
import Framework.HonestNodeProof
import Framework.Link.Params
import Framework.Netaux.NetworkAbstractionProof

open Runtime (NodeID Time)

namespace EnumeratedNetwork

def NodesAtDirectory {N Nonce : Type} (dirOf : N → Runtime.Directory.Indexed)
    (crypto : Cryptosystem Nonce) (addr : Addresses crypto.members) (st : State N) :
    Prop :=
  ∀ (i : Nat) (n : N), HonestNode st.nodes i n →
    (dirOf n).dir = crypto.directory addr ∧ (dirOf n).size = st.nodes.length

theorem NodesAtDirectory.procedures {N Nonce : Type}
    {dirOf : N → Runtime.Directory.Indexed} {crypto : Cryptosystem Nonce} {addr : Addresses crypto.members}
    {st : State N} (h : NodesAtDirectory dirOf crypto addr st) {i : Nat} {n : N}
    (hn : HonestNode st.nodes i n) (signed : Finset Envelope) (time : Time) :
    (EnumeratedNetwork.procedures crypto (honestNodes st.nodes) signed time).atNodes
        (dirOf n) =
      nodeProcedures crypto (dirOf n) (honestNodes st.nodes) signed time :=
  EnumeratedNetwork.procedures_atNodes crypto _ signed time _ (h i n hn).1.symm
    (by rw [(h i n hn).2]; simp [honestNodes])

theorem NodesAtDirectory.procedures_get! {N Nonce : Type} [Inhabited N]
    {dirOf : N → Runtime.Directory.Indexed} {crypto : Cryptosystem Nonce} {addr : Addresses crypto.members}
    {st : State N} (h : NodesAtDirectory dirOf crypto addr st) {i : Nat}
    (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome = true)
    (signed : Finset Envelope) (time : Time) :
    (EnumeratedNetwork.procedures crypto (honestNodes st.nodes) signed time).atNodes
        (dirOf st.nodes[i]!.get!) =
      nodeProcedures crypto (dirOf st.nodes[i]!.get!) (honestNodes st.nodes)
        signed time :=

  h.procedures (honestNode_iff_get!.2 ⟨hi, hs, rfl⟩) signed time

theorem NodesAtDirectory.init {P N Nonce : Type}
    {dirOf : N → Runtime.Directory.Indexed}
    {pdir : P → Runtime.Directory.Indexed} {crypto : Cryptosystem Nonce} {addr : Addresses crypto.members}
    {init : Runtime.Initializer P N} {params : List (Option P)}
    (hD : ProofBuilder.Params.DirectoryAt pdir (crypto.directory addr) params)
    (hsz : ∀ (i : Nat) (p : P), HonestNode params i p →
      (pdir p).size = params.length)
    (hinit : ∀ p, dirOf (init p) = pdir p) (st : State N)
    (hst : st.nodes = initNodes init params) :
    NodesAtDirectory dirOf crypto addr st := by
  intro i n hn
  rw [hst] at hn ⊢
  simp only [HonestNode, initNodes_get] at hn
  cases hp : params[i]? with
  | none => simp [hp] at hn
  | some op =>
    cases op with
    | none => simp [hp] at hn
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq] at hn
      rw [← hn, hinit]
      refine ⟨hD i p hp, ?_⟩
      rw [hsz i p hp]
      simp [initNodes, Dafny.Seq.gen]

theorem NodesAtDirectory.of_nodes {N Nonce : Type}
    {dirOf : N → Runtime.Directory.Indexed} {crypto : Cryptosystem Nonce} {addr : Addresses crypto.members}
    {st st' : State N} (h : NodesAtDirectory dirOf crypto addr st)
    (he : st'.nodes = st.nodes) : NodesAtDirectory dirOf crypto addr st' := by
  unfold NodesAtDirectory; rw [he]; exact h

theorem NodesAtDirectory.nextState {N C Nonce : Type}
    {dirOf : N → Runtime.Directory.Indexed} {crypto : Cryptosystem Nonce} {addr : Addresses crypto.members}
    (handle : Handler N C Nonce)
    (hkeep : ∀ n input, dirOf (handle n input).1 = dirOf n)
    {st : State N} (h : NodesAtDirectory dirOf crypto addr st)
    (tr : Transition C Nonce) :
    NodesAtDirectory dirOf crypto addr (EnumeratedNetwork.nextState crypto addr handle st tr) := by
  by_cases hok : TransitionOk st tr
  · rcases tr with g | ⟨dest, ctx, l⟩
    · refine h.of_nodes ?_
      rcases g with _ | _ | _ <;> simp [EnumeratedNetwork.nextState, hok]
    · have hd : dest < st.nodes.length := hok.1
      have hs : st.nodes[dest]!.isSome = true := hok.2.1
      simp only [EnumeratedNetwork.nextState, hok, not_true_eq_false, ↓reduceDIte]
      intro i n hn
      simp only [HonestNode] at hn
      simp only [List.length_set]
      by_cases hi : i = dest
      · subst hi
        rw [List.getElem?_set_self hd] at hn
        simp only [Option.some.injEq] at hn
        rw [← hn, hkeep]
        exact h i _ (honestNode_iff_get.2 ⟨⟨hd, hs⟩, rfl⟩)
      · rw [List.getElem?_set_ne (Ne.symm hi)] at hn
        exact h i n hn
  · refine h.of_nodes ?_
    rcases tr with g | ⟨dest, ctx, l⟩
    · simp [EnumeratedNetwork.nextState, hok]
    · rcases l with _ | _ | _ <;> simp [EnumeratedNetwork.nextState, hok]

end EnumeratedNetwork
