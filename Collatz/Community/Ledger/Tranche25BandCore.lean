import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche25BandCore

/- Tranche-25 band-emptiness arithmetic core
for lean-ce72733dfde4 (note n-6ffbd715cf):
89-template R6 cover state, 4963 missing quad
lifts mod 746496, mod36 distribution
{26:1525, 14:1350, 2:961, 11:822, 34:189,
25:116}, candidate pools 1066 and 640 with
zero adopt-band candidates, A=11 greedy gains
123 and 132 doubled lifts.
Exact-verified: distribution sums to 4963;
497664 - 4963 = 492701 and the covered
fraction 492701/497664 lies strictly between
99/100 and 991/1000 (decimal 0.9900274080504116
as printed); 123 + 132 = 255.
Proved: those identities and bounds only.
NOT proved here: cover state, band emptiness
of either pool, greedy gains, template cover.
Collatz is not proved. -/

theorem mod36_sum :
    1525 + 1350 + 961 + 822 + 189 + 116 = 4963 := by norm_num

theorem covered_count : 497664 - 4963 = 492701 := by norm_num

theorem covered_frac_bounds :
    (99 : ℚ) / 100 < 492701 / 497664 ∧
    (492701 : ℚ) / 497664 < 991 / 1000 := by
  constructor <;> norm_num

theorem gain_sum : 123 + 132 = 255 := by norm_num

theorem pools_pos : 0 < 640 ∧ 640 < 1066 := by
  constructor <;> norm_num

end CollatzConjecture.Tranche25BandCore
