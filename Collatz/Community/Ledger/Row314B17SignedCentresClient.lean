import Collatz.Community.Ledger.Row314B17SignedCentres

namespace CollatzConjecture.Row314B17SignedCentresClient
open Row314DirectAffineCoupons (stock val)
open Row314B17SignedCentres

theorem original128 (k : ℕ)
    (middle : stock (6601223327370879405021490 + 70663864180791861451948032 * k) = 2^65 * (6601223327370879405021490 + 70663864180791861451948032 * k)) :
    Row314CommonRank.Paid stock (22920914331148886822991 + 245360639516638407819264 * k) ∨
      Row314PaidCrossed.Crossed stock (22920914331148886822991 + 245360639516638407819264 * k) := by
  apply issuer128 k
  · unfold Row314CommonRank.parent val source128
    omega
  · exact middle

#print axioms original128

theorem original118 (k : ℕ)
    (middle : stock (253970349011247477225236278220059428972550450 + 325879554450609732426911228763223042113404928 * k) = 2^65 * (253970349011247477225236278220059428972550450 + 325879554450609732426911228763223042113404928 * k)) :
    Row314CommonRank.Paid stock (881841489622387073698737077152984128376911 + 1131526230731283793148997322094524451782656 * k) ∨
      Row314PaidCrossed.Crossed stock (881841489622387073698737077152984128376911 + 1131526230731283793148997322094524451782656 * k) := by
  apply issuer118 k
  · unfold Row314CommonRank.parent val source118
    omega
  · exact middle

#print axioms original118

end CollatzConjecture.Row314B17SignedCentresClient
