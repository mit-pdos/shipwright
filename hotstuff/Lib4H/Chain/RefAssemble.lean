import Lib4H.Chain.RefProof
import Lib4H.Chain.RefContext
import Lib4H.Chain.RefQueryLock

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)

namespace ChainRestriction

namespace RefAssemble

variable {M P Nonce : Type}

theorem entryChecked_iff (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) :
    CtxEntryChecked pcall0 codec st ↔ RefContext.EntryChecked pcall0 codec st :=
  Iff.rfl

theorem payloadChecked_iff (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) :
    CtxPayloadChecked pcall0 codec st ↔
      RefContext.PayloadChecked pcall0 codec st :=
  Iff.rfl

theorem query_condition (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) :
    ProofBuilder.TransparentSemiReducedConditionsQuery crypto codec
      (refinement pcall0 params crypto).Invar
      ((cVx M P Nonce).Qyp crypto codec pcall0)
      ((aVx M P Nonce).Qyp crypto codec (interpretPrivateCall pcall0))
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn
      ChainImplementation.interface := by
  intro st id evt qy ⟨hI, hq⟩
  exact query_valid hq hI.2.2.2.1 hI.2.2.2.2.params hI.2.2.2.2.leaders hI.2.1 hI.2.2.1
    hI.2.2.2.2.decodes hI.2.2.2.2.pcerts

def ContextGaps (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Query) (d : NodeID) (c : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce),
    tr.base = .local_ d c l →
    d < st.nodes.length → st.nodes[d]!.isSome = true →
    ChainEdgeInvar pcall0 codec st →
    (cVx M P Nonce).Qyp crypto codec pcall0 st d
      (EnumeratedNetwork.transitionEvent crypto tr.base) q →
    aCond crypto codec pcall0
      (ProofBuilder.semiInterpretStateExtra codec
        (refinement pcall0 params crypto).refst
        (refinement pcall0 params crypto).refn st)
      { base := tr.base,
        abs := (refinement pcall0 params crypto).reftr crypto codec st tr
          (some q) } →
    ∀ w, RefContext.HeldUnseal pcall0 codec st c.toReads w ∧
      RefContext.SendUnseals pcall0 codec st c.toReads w

theorem context_condition (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hgap : ContextGaps pcall0 params crypto codec) :
    ProofBuilder.TransparentSemiReducedConditionsContext crypto codec
      (cVx M P Nonce).ctx0 ChainImplementation.context
      (refinement pcall0 params crypto).Invar
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn
      (refinement pcall0 params crypto).reftr
      ((cVx M P Nonce).Qyp crypto codec pcall0)
      (cCond crypto codec pcall0)
      (aCond crypto codec pcall0) :=
  RefContext.context_of_clauses pcall0 params crypto codec
    (fun st tr q d c l hb hd hs hI hq hA => by
      have hw := hgap st tr q d c l hb hd hs hI hq hA
      exact ⟨viewChangeLocalized_of hq hI.2.2.2.2.params, hI.2.2.2.2.params, fun w =>
        ⟨(hw w).1, hI.2.2.2.2.entry, hI.2.2.2.2.payload, (hw w).2⟩⟩)

def StepPremise (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) : Prop :=
  ChainEdgeInvar pcall0 codec st ∧
  ProofBuilder.QueryValidity crypto codec
    ((cVx M P Nonce).Qyp crypto codec pcall0) st tr.base q ∧
  aCond crypto codec pcall0
    (ProofBuilder.semiInterpretStateExtra codec
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn st)
    { base := tr.base,
      abs := (refinement pcall0 params crypto).reftr crypto codec st tr q }

def InvarKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr q, StepPremise pcall0 params crypto codec st tr q →
    ChainEdgeInvar pcall0 codec (nextState pcall0 crypto codec st tr q)

def ExtraKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr q, StepPremise pcall0 params crypto codec st tr q →
    interpretExtra (nextState pcall0 crypto codec st tr q) =
      (aVx M P Nonce).extra' crypto codec (interpretPrivateCall pcall0)
        (ProofBuilder.semiInterpretStateExtra codec
          (refinement pcall0 params crypto).refst
          (refinement pcall0 params crypto).refn st)
        { base := tr.base,
          abs := (refinement pcall0 params crypto).reftr crypto codec st tr q }

theorem transition_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hinv : InvarKept pcall0 params crypto codec)
    (hext : ExtraKept pcall0 params crypto codec) :
    ProofBuilder.TransparentSemiReducedConditionsTransition crypto
      codec (cVx M P Nonce).ctx0 ChainImplementation.context
      (refinement pcall0 params crypto).Invar
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn
      (refinement pcall0 params crypto).reftr
      ((cVx M P Nonce).extra' crypto codec pcall0)
      ((aVx M P Nonce).extra' crypto codec (interpretPrivateCall pcall0))
      ((cVx M P Nonce).node' crypto codec pcall0)
      (cVx M P Nonce).Tickp
      ((cVx M P Nonce).Qyp crypto codec pcall0)
      (aCond crypto codec pcall0) :=
  fun st tr q hp => ⟨hinv st tr q hp, hext st tr q hp⟩

structure Open (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop where
  contextGaps : ContextGaps pcall0 params crypto codec
  invarKept : InvarKept pcall0 params crypto codec
  extraKept : ExtraKept pcall0 params crypto codec
  transitionNode : ProofBuilder.TransparentSemiReducedConditionsTransitionNode
    crypto codec (cVx M P Nonce).ctx0 ChainImplementation.context
    (refinement pcall0 params crypto).Invar
    (refinement pcall0 params crypto).refst
    (refinement pcall0 params crypto).refn
    (refinement pcall0 params crypto).reftr
    ((cVx M P Nonce).extra' crypto codec pcall0)
    ((aVx M P Nonce).extra' crypto codec (interpretPrivateCall pcall0))
    ((cVx M P Nonce).node' crypto codec pcall0)
    ((aVx M P Nonce).node' crypto codec (interpretPrivateCall pcall0))
    (cVx M P Nonce).Tickp
    ((cVx M P Nonce).Qyp crypto codec pcall0)
    (aCond crypto codec pcall0)
  task : ProofBuilder.TransparentSemiReducedConditionsTransitionTask crypto
    codec (cVx M P Nonce).ctx0 ChainImplementation.context
    (refinement pcall0 params crypto).Invar
    (refinement pcall0 params crypto).Less
    (refinement pcall0 params crypto).refst
    (refinement pcall0 params crypto).refn
    (refinement pcall0 params crypto).reftr
    (refinement pcall0 params crypto).measure
    ((cVx M P Nonce).extra' crypto codec pcall0)
    ((cVx M P Nonce).node' crypto codec pcall0)
    (cVx M P Nonce).Tickp
    ((cVx M P Nonce).Qyp crypto codec pcall0)
    ((cVx M P Nonce).Fair crypto codec pcall0)
    ((aVx M P Nonce).Fair crypto codec (interpretPrivateCall pcall0))
    (aCond crypto codec pcall0)

theorem remaining_of {pcall0 : PrePrivateCall M P}
    {params : List (Option ChainAPI.Parameters)} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (View × M)} (h : Open pcall0 params crypto codec) :
    Remaining pcall0 params crypto codec :=
  { query := query_condition pcall0 params crypto codec,
    transition := transition_of pcall0 params crypto codec h.invarKept
      h.extraKept,
    transitionNode := h.transitionNode,
    task := h.task,
    context := context_condition pcall0 params crypto codec h.contextGaps }

theorem proof_ok_assembled [DecidableEq M]
    (hopen : ∀ (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
      (addr : EnumeratedNetwork.Addresses crypto.members)
      (codec : Codec.Bytes (View × M))
      (params : List (Option ChainAPI.Parameters)),
      ChainFrom (crypto.directory addr) params →
      Open pcall0 params crypto codec) :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) :=
  proof_ok_of fun pcall0 crypto addr codec params h =>
    remaining_of (hopen pcall0 crypto addr codec params h)

theorem proof_from_assembled [DecidableEq M]
    (hopen : ∀ (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
      (addr : EnumeratedNetwork.Addresses crypto.members)
      (codec : Codec.Bytes (View × M))
      (params : List (Option ChainAPI.Parameters)),
      ChainFrom (crypto.directory addr) params →
      Open pcall0 params crypto codec) :
    ProofBuilderImplementation.EdgeFrom ChainFrom ViewsJoinFrom
      (proof (M := M) (P := P) (Nonce := Nonce)) :=
  proof_from_of fun pcall0 crypto addr codec params h =>
    remaining_of (hopen pcall0 crypto addr codec params h)

end RefAssemble

end ChainRestriction
