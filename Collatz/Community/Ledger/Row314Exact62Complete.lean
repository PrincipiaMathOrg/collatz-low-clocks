import Collatz.Community.Ledger.Row314Exact62CouponSwitch
import Collatz.Community.Ledger.Row314Exact62Coupons
import Collatz.Community.Ledger.Row314Exact62Original

namespace CollatzConjecture.Row314Exact62Complete

/-- Supply the original buyer theorem with the full registered donor table. -/
theorem funded : Row314Exact62Original.Funded := by
  intro h t addr
  exact Row314Exact62CouponSwitch.funded_of_options addr (Row314Exact62Coupons.total t)

/-- All natural lifts of the signed (1,62) buyer at its literal earlier-comparison price. -/
theorem original (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (Row314Exact62Original.buyer n)) :
    ThreeLowPairRank.Q P (Row314Exact62Original.buyer n) :=
  Row314Exact62Original.original funded n inv below

#print axioms funded
#print axioms original
end CollatzConjecture.Row314Exact62Complete
