import Collatz.Community.Ledger.Row314CommonRank

namespace CollatzConjecture.Row314ParentEq

/-- The row-314 common-rank parent at height `h` is `82 + 288 * h`.
This is the definitional unfolding of `Row314CommonRank.parent`. -/
theorem parent_eq (h : ℕ) :
    CollatzConjecture.Row314CommonRank.parent h = 82 + 288 * h :=
  rfl

#print axioms parent_eq

end CollatzConjecture.Row314ParentEq
