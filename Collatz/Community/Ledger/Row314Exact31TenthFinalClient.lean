import Collatz.Community.Ledger.Row314Exact31TenthFinal

namespace CollatzConjecture.Row314Exact31TenthFinalClient
open Row314Exact31ThirdCharge (buyer)

/-- Each of the last three coefficient readings yields the original priced comparison. -/
theorem original (t : ℕ) (seen : Row314CofactorCharge.reading 4036138705162619529490 39 21 1157554 0 17 (buyer t) ∨ Row314CofactorCharge.reading 4036138705162619529490 39 21 67974238 0 20 (buyer t) ∨ Row314CofactorCharge.reading 4036138705162619529490 39 21 1230235705 0 20 (buyer t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer t)) :
    ThreeLowPairRank.Q P (buyer t) := by
  rcases seen with first | second | third
  · exact Row314Exact31TenthFinal.interior.original t first inv prior
  · exact Row314Exact31TenthFinal.firstCalled.original t second inv prior
  · exact Row314Exact31TenthFinal.secondCalled.original t third inv prior

#print axioms original
end CollatzConjecture.Row314Exact31TenthFinalClient
