import Mathlib
import Collatz.Community.Ledger.SourceRuleDescentChainTerminal

/- [lean-i] BACKUP do-not-submit until
   SourceRuleDescentChainTerminal lands (one in-flight
   check discipline); append after
   IncidenceGroundedOrSmallerPackage on next driver
   restart. Unique component minimum
   (lean-0bbef7abaf72): any two descent chains from
   P-elements to terminal (least) endpoints end at the
   same endpoint, and every P-element has a chain to
   that unique least endpoint. Consumer: the component
   minimum extracted by a finite request path is
   independent of the chosen starting element/path, so
   grounding at the minimum is well-defined. Abstract
   only: component graph, actual requests/pivots,
   incidence identification and StepOnS NOT established.
   Collatz not proved. -/

namespace SourceRuleDescentChainUniqueMin

open SourceRuleDescentChain

theorem terminal_endpoint_unique (P : ℕ → Prop)
    {a b z w : ℕ}
    (hz : DescentChain P a z)
    (hw : DescentChain P b w)
    (hzmin : ∀ y : ℕ, P y → z ≤ y)
    (hwmin : ∀ y : ℕ, P y → w ≤ y) :
    z = w :=
  le_antisymm (hzmin w hw.end_mem) (hwmin z hz.end_mem)

theorem exists_unique_minimal_chain (P : ℕ → Prop)
    {n : ℕ} (hn : P n) :
    ∃ z : ℕ, DescentChain P n z ∧ P z ∧ z ≤ n ∧
      (∀ y : ℕ, P y → z ≤ y) ∧
      (∀ m w : ℕ, P m → DescentChain P m w →
        (∀ y : ℕ, P y → w ≤ y) → w = z) := by
  obtain ⟨z, hchain, hzP, hzn, hzmin⟩ :=
    SourceRuleDescentChainTerminal.exists_chain_to_minimal_le
      P hn
  exact ⟨z, hchain, hzP, hzn, hzmin,
    fun m w _ hw hwmin =>
      terminal_endpoint_unique P hw hchain hwmin hzmin⟩

end SourceRuleDescentChainUniqueMin
