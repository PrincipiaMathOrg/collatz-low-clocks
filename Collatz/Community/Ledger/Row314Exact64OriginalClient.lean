import Collatz.Community.Ledger.Row314Exact64Original

namespace CollatzConjecture.Row314Exact64OriginalClient

/-- A fresh importer at the literal original buyer, for every invariant predicate. -/
theorem literal (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82+576*(26974251279251552843+2^66*n))) :
    P (82+576*(26974251279251552843+2^66*n)) ↔
      P (9*(82+576*(26974251279251552843+2^66*n))-1) :=
  Row314Exact64Original.original n inv below

#print axioms literal
end CollatzConjecture.Row314Exact64OriginalClient
