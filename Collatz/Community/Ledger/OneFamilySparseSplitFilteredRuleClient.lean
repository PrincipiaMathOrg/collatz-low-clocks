import Collatz.Community.Ledger.OneFamilySparseSplitFilteredRule

namespace CollatzConjecture.OneFamilySparseSplitFilteredRuleClient

open TriplingOneFamilySparseRequests (Q SourceRule)
open OneFamilyChainEndToEnd (V)
open OneFamilySparseSplitFilteredRule (requests Live)
open TriplingFullHorizonResidual (Residual4)

/-- An importer consumes the actual filtered source rule and the ordinary prefix
at the unmodified price of every payer c. -/
theorem rule_and_original_rooted_prefix :
    SourceRule requests ∧ ∀ c,
      (∀ d, 0 < d → Live d → Residual4 d → d < V c → Q ReachesOne d) →
      ∀ y, 0 < y → 196609*y ≤ V c → ReachesOne y := by
  refine ⟨OneFamilySparseSplitFilteredRule.source_rule,?_⟩
  intro c earlier y py cash
  exact (OneFamilySparseSplitFilteredRule.original_interval
    OneFamilyChainEndToEnd.reachesOne_shortcut_invariant py cash earlier).mpr ⟨0,rfl⟩

#print axioms rule_and_original_rooted_prefix
end CollatzConjecture.OneFamilySparseSplitFilteredRuleClient
