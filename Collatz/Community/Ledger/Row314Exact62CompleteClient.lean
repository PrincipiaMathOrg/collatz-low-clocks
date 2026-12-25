import Collatz.Community.Ledger.Row314Exact62Complete

namespace CollatzConjecture.Row314Exact62CompleteClient

/-- The importing statement keeps the original invariant predicate and price for each cofactor. -/
theorem every_cofactor (n : ℕ) (P : ℕ → Prop)
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82 + 576 * (17750879242396777035 + 2^64 * n))) :
    P (82 + 576 * (17750879242396777035 + 2^64 * n)) ↔
      P (9 * (82 + 576 * (17750879242396777035 + 2^64 * n)) - 1) :=
  Row314Exact62Complete.original n inv below

#print axioms every_cofactor
end CollatzConjecture.Row314Exact62CompleteClient
