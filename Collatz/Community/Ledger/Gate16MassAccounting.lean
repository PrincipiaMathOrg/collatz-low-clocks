import Mathlib

namespace Gate16MassAccounting

/-- Generic depth-25 mass accounting: if `win + residual = total` and
`win = cur + gain`, then the residual drops by exactly the gain. -/
theorem residual_drop {total cur win residual gain : ℕ}
    (hwin : win + residual = total) (hcur : cur ≤ total)
    (hgain : win = cur + gain) :
    residual + gain = total - cur := by
  omega

/-- Generic gain split: total gain is the sum of the target gain and
spill, so spill is the difference. -/
theorem spill_eq {gain gain9 spill : ℕ} (h : gain = gain9 + spill) :
    spill = gain - gain9 := by
  omega

/-- Exact Gate16 depth-25 census numbers from n-e81871ee39, in units of
`2^-29`: total mass, current win, and the raw9-2000 / raw9-4000 wins.
These are accounting identities for the reported census; the census
computation itself is not reproved here. -/
theorem census_identities :
    2048401 + 496856 = 2545257 ∧
    2199009 = 2048401 + 150608 ∧
    2244777 + 300480 = 2545257 ∧
    2244777 = 2048401 + 196376 ∧
    196376 = 127552 + 68824 := by
  norm_num

/-- Current coverage is between 80% and 81% of total depth-25 mass. -/
theorem cur_coverage_bounds :
    80 * 2545257 < 100 * 2048401 ∧ 100 * 2048401 < 81 * 2545257 := by
  norm_num

/-- Adding raw9 ranks 1-2000 crosses 85% coverage. -/
theorem raw9_2000_crosses_85 :
    85 * 2545257 < 100 * 2199009 := by
  norm_num

/-- Adding raw9 ranks 1-4000 gives coverage between 88% and 89%, with
residual 300480 units. -/
theorem raw9_4000_coverage_bounds :
    88 * 2545257 < 100 * 2244777 ∧ 100 * 2244777 < 89 * 2545257 := by
  norm_num

/-- Spill at raw9-4000 is 35% of the gain, to within one unit:
`68824 / 196376` lies between 35/100 and 351/1000. -/
theorem spill_fraction_bounds :
    35 * 196376 < 100 * 68824 ∧ 1000 * 68824 < 351 * 196376 := by
  norm_num

end Gate16MassAccounting
