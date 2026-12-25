import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche39TemplateCore

/- Tranche-39 template arithmetic core for
lean-2cb85b2ed249 (note n-0ccd42c407):
adopted templates pe[10,1] length 38 gain 36
lifts all class 11, pe[9,3] length 46 gain 208
all class 26, pe[12,1] length 24 gain 110
lifts {2:31, 14:23, 26:56}; 122-template cover
state 14048 missing lifts mod36 {26:3880,
14:4163, 2:2389, 11:2684, 34:468, 25:464},
density 0.992943029835391, L = 2985984.
Maintainer steer: s=7 cover bypassed, census
rows not a link. Census arithmetic only.
Exact-verified: gain sum 31+23+56 = 110;
distribution sums to 14048; total lifts
1990656 = 2 * 2985984 / 3; covered count
1990656 - 14048 = 1976608, covered fraction
between 992/1000 and 993/1000; L divisible
by 36, so residue classes mod 36 preserved.
NOT proved: sequences, validity, gains, cover.
Collatz is not proved. -/

theorem gain_c_sum : 31 + 23 + 56 = 110 := by norm_num

theorem mod36_sum :
    3880 + 4163 + 2389 + 2684 + 468 + 464 = 14048 := by
  norm_num

theorem total_lifts : 2 * 2985984 / 3 = 1990656 := by
  norm_num

theorem covered_count : 1990656 - 14048 = 1976608 := by
  norm_num

theorem covered_frac_bounds :
    (992 : ℚ) / 1000 < 1976608 / 1990656 ∧
    (1976608 : ℚ) / 1990656 < 993 / 1000 := by
  constructor <;> norm_num

theorem period_mod36 : 2985984 % 36 = 0 := by norm_num

theorem class_preserved {y : ℤ} {r : ℤ}
    (hy : y % 36 = r) : (y + 2985984) % 36 = r := by
  omega

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    1 + 729 * y ≠ y := by omega

end CollatzConjecture.Tranche39TemplateCore
