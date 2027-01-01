import Collatz.Community.Ledger.OneFamilySparseSplitSources

namespace CollatzConjecture.OneFamilySparseSplitSourcesClient
open OneFamilySparseSplitSources

theorem all_three {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (a t : ℕ)
    (listed : a = 867327 ∨ a = 535551 ∨ a = 701439)
    (prior : ∀ y, 0 < y → y < a + 497664*t → P y) : P (a + 497664*t) := by
  rcases listed with rfl | rfl | rfl
  · exact cannot_be_first inv .q6159 t prior
  · exact cannot_be_first inv .q12184 t prior
  · exact cannot_be_first inv .q12186 t prior

#print axioms all_three
end CollatzConjecture.OneFamilySparseSplitSourcesClient
