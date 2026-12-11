import Lib4.Replica.Fold
import Lib4.Replica.Spec
import Lib4.Frontend.Spec
import Lib4.Pbft3.RSMImplementation
import Lib4.ReplicationService.Spec
import Framework.Linkaux.ZeroExtensionSpec
import Lib4.OptionalBroadcast.AbstractProtocol2OptionalBroadcast

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue)
open Classical

namespace ReplicationServiceRestriction

abbrev Message (M : Type) := RSMImplementation.Message2 M

abbrev LSMessage (M : Type) := ReplicatedLogServiceAPI.Message3 M

abbrev MessageL (LM : Type) := RSMImplementation.Message2L LM

abbrev Parameters2 (Machine : Type) := RSMImplementation.Parameters2 Machine

abbrev Context := RSMImplementation.Context2

abbrev Query (Result : Type) := RSMImplementation.Query2

abbrev StackExtra (P1 P3 Machine Result : Type) :=
  AbstractReplica.ExtraState P1 P3 Machine Result

abbrev StackNode (_Machine _Result : Type) := AbstractReplica.Node

abbrev ExtraState (P1 P3 P5 Machine Result : Type) :=
  JoinToExample.X2 (AbstractFrontend.ExtraState P5)
    (ZeroExtensionSpec.Extra (StackExtra P1 P3 Machine Result) Unit)

abbrev Node (Machine Result : Type) :=
  JoinToExample.X2 AbstractFrontend.Node
    (ZeroExtensionSpec.Seat (StackNode Machine Result))

abbrev State (P1 P3 P5 Machine Result : Type) :=
  ProofBuilder.AbstractState (ExtraState P1 P3 P5 Machine Result) (Node Machine Result)

abbrev ExtraTransition (P1 P3 P5 : Type) :=
  JoinToExample.X2 (AbstractFrontend.ExtraTransition P5)
    (AbstractReplica.ExtraTransition P1 P3)

abbrev Task :=
  JoinToExample.U2 AbstractFrontend.Task AbstractReplica.Task

abbrev StackSig (P1 P3 Machine Result : Type) : ProofBuilder.Sig Unit Unit Unit :=
  .mk (StackExtra P1 P3 Machine Result) (AbstractReplica.ExtraTransition P1 P3)
    (StackNode Machine Result)
    ReplicaAPI.Context ReplicaAPI.Query AbstractReplica.Task

abbrev sig (PC P1 P3 P5 Machine Result M : Type) :
    ProofBuilder.Sig (Parameters2 Machine) PC M :=
  .mk (ExtraState P1 P3 P5 Machine Result) (ExtraTransition P1 P3 P5)
    (Node Machine Result) Context (Query Result) Task

abbrev Transition (P1 P3 P5 Operation Nonce : Type) :=
  AbstractNetwork.Transition (ReplicationServiceAPI.Context Operation) Nonce
    (ExtraTransition P1 P3 P5)

abbrev PrePrivateCall (LM P1 P5 : Type) :=
  JoinToExample.X2
    (Codec.Bytes FrontendAPI.Message →
      AbstractFrontend.PrivateCall P5)
    (ZeroExtensionSpec.PrivateCall
      (Codec.Bytes (AbstractReplica.MessageL LM) → AbstractReplica.PrivateCall P1))

abbrev Private (P1 P3 P5 Machine Result : Type) :=
  ExtraState P1 P3 P5 Machine Result × List (Option (Node Machine Result))

abbrev Pfx := Nat × Nat × Nat × Nat × Nat

abbrev Edge (P1 P3 P5 : Type) (T : ReplicationServiceAPI.ServiceType)
    (LM Nonce : Type) :=
  ProofBuilder.AbstractEdge (ExtraState P1 P3 P5 T.Machine T.Result)
    (AbstractReplicationService.ExtraState
      (Private P1 P3 P5 T.Machine T.Result) T)
    (ExtraTransition P1 P3 P5)
    (AbstractReplicationService.ExtraTransition
        (Private P1 P3 P5 T.Machine T.Result) T)
    (Node T.Machine T.Result)
    (AbstractReplicationService.Node T)
    (MessageL LM)
    (Query T.Result)
    (ReplicationServiceAPI.Context T.Operation)
    Nonce
    Task
    AbstractReplicationService.Task
    Pfx

def interpretPrivate {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Private P1 P3 P5 Machine Result :=
  (st.extra, st.nodes)

def nDir {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Runtime.Members :=
  st.extra.second.dir

def rDir {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Runtime.Directory :=
  st.extra.second.pub.2

def toM {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (j : NodeID) : Option NodeID :=
  ZeroExtensionRanks.toMember (nDir st) (rDir st) j

def toF {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (i : NodeID) : NodeID :=
  ZeroExtensionRanks.toFull (nDir st) (rDir st) i

def sSt {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) :
    ProofBuilder.AbstractState (StackExtra P1 P3 Machine Result)
      (StackNode Machine Result) :=
  ZeroExtensionSpec.projAbs (S := StackSig P1 P3 Machine Result)
    (AbstractProtocol2OptionalBroadcast.state2 st)

theorem sSt_extra {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) :
    (sSt st).extra = st.extra.second.a := rfl

theorem sSt_nodes {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) :
    (sSt st).nodes = ZeroExtensionSpec.projSeats (nDir st) (rDir st)
      (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes) := rfl

@[simp] theorem sSt_nodes_length {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) :
    (sSt st).nodes.length = (rDir st).size := by
  simp [sSt_nodes]

def lsIssuers {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Nat :=
  st.extra.second.a.first.params.issuers

def repsOf {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : List NodeID :=
  st.extra.first.params.replicas

def SizesFit {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Prop :=
  lsIssuers st = st.nodes.length ∧
    st.extra.second.a.second.params.dir.size = st.nodes.length

noncomputable def cvsOps (A : ReplicationServiceAPI.App)
    (dir : Runtime.Members) (size : Nat) :
    ReplicationServiceAPI.Logged A.toServiceType →
      List ClientValueCodec.ClientValue →
        List (Runtime.PublicKey × A.Operation)
  | _, [] => []
  | l, cv :: cvs =>
    (if h : ReplicaAPI.AppliesCV A.opcodec size l cv then
      [(ExecutorAPI.keyAt dir cv.src,
        (A.opcodec.dec cv.pay).get h.2.2.2)] else []) ++
      cvsOps A dir size (ReplicaAPI.applyCV A dir size l cv) cvs

theorem keyAt_rank? (dir : Runtime.Members) (i : NodeID) (h : i < dir.size) :
    dir.rank? (ExecutorAPI.keyAt dir i) = some i := by
  have h' : i < dir.ranked.length := by rw [Runtime.Members.length_ranked]; exact h
  unfold ExecutorAPI.keyAt Runtime.Members.key?
  rw [List.getElem?_eq_getElem h', Option.getD_some]
  exact dir.rank?_getElem i h'

theorem execAll_apply {Private Nonce : Type} (A : ReplicationServiceAPI.App)
    (crypto : EnumeratedNetwork.Cryptosystem Nonce)
    (ast : AbstractReplicationService.State Private A.toServiceType)
    (hsz : ast.nodes.length ≤ crypto.members.size)
    (l : ReplicationServiceAPI.Logged A.toServiceType)
    (cv : ClientValueCodec.ClientValue)
    (rest : List (Runtime.PublicKey × A.Operation))
    (ha : ReplicaAPI.AppliesCV A.opcodec ast.nodes.length l cv)
    (hs : ∀ hs : ast.nodes[cv.src]!.isSome = true,
        ∃ hc : cv.cnt < (ast.nodes[cv.src]!.get hs).issued.length,
          (ast.nodes[cv.src]!.get hs).issued[cv.cnt] =
            (A.opcodec.dec cv.pay).get ha.2.2.2) :
    AbstractReplicationService.execAll A.toService crypto ast
        ((ExecutorAPI.keyAt crypto.members cv.src,
          (A.opcodec.dec cv.pay).get ha.2.2.2) :: rest) l =
      AbstractReplicationService.execAll A.toService crypto ast rest
        (ReplicaAPI.applyCV A crypto.members ast.nodes.length l cv) := by
  obtain ⟨h2, h3, h4, h5⟩ := ha
  simp only [AbstractReplicationService.execAll,
    keyAt_rank? crypto.members cv.src (Nat.lt_of_lt_of_le h2 hsz), h2, h3, and_self,
    ↓reduceIte]
  unfold ReplicaAPI.applyCV
  rw [dite_of_pos ⟨h2, h3, h4, h5⟩]
  simp only
  rcases hn : ast.nodes[cv.src]! with _ | node
  · simp only [h4]
  · obtain ⟨hc, hi⟩ := hs (by simp [hn])
    simp only [hn, Option.get_some] at hc hi
    simp only [← h4, List.getElem?_eq_getElem hc, hi]

theorem execAll_cvs {Private Nonce : Type} (A : ReplicationServiceAPI.App)
    (crypto : EnumeratedNetwork.Cryptosystem Nonce)
    (ast : AbstractReplicationService.State Private A.toServiceType)
    (hsz : ast.nodes.length ≤ crypto.members.size)
    (rest : List (Runtime.PublicKey × A.Operation)) :
    ∀ (cvs : List ClientValueCodec.ClientValue)
      (l : ReplicationServiceAPI.Logged A.toServiceType),
    (∀ cv ∈ cvs, ∀ hd : (A.opcodec.dec cv.pay).isSome = true,
      ∀ hs : ast.nodes[cv.src]!.isSome = true,
        ∃ hc : cv.cnt < (ast.nodes[cv.src]!.get hs).issued.length,
          (ast.nodes[cv.src]!.get hs).issued[cv.cnt] =
            (A.opcodec.dec cv.pay).get hd) →
    AbstractReplicationService.execAll A.toService crypto ast
        (cvsOps A crypto.members ast.nodes.length l cvs ++ rest) l =
      AbstractReplicationService.execAll A.toService crypto ast rest
        (cvs.foldl (ReplicaAPI.applyCV A crypto.members ast.nodes.length) l) := by
  intro cvs
  induction cvs with
  | nil => intro l _; rfl
  | cons cv cvs ih =>
    intro l h
    have h' := fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [cvsOps, List.foldl_cons, List.append_assoc]
    by_cases ha : ReplicaAPI.AppliesCV A.opcodec ast.nodes.length l cv
    · rw [dite_of_pos ha, List.singleton_append,
        execAll_apply A crypto ast hsz l cv _ ha (h cv (List.mem_cons_self ..) _)]
      exact ih _ h'
    · rw [dite_of_neg ha, List.nil_append]
      have : ReplicaAPI.applyCV A crypto.members ast.nodes.length l cv = l := by
        unfold ReplicaAPI.applyCV; rw [dite_of_neg ha]
      rw [this]
      exact ih _ h'

end ReplicationServiceRestriction
