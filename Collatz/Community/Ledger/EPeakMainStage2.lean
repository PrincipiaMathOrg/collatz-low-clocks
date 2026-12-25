import Mathlib

/- E_peak main-coordinate stage 2 (lean-087af5e16c48).
Numeric corollaries of stage 1 ratio bounds, abstract only:
ratio width 738/665 - 3087/5184 = 196993/383040; under
0 < main <= 1 and q >= 0 the stage-1 theta upper expression
is <= 2733/665, and rem > main/2. Concrete E/gap definitions,
ratio bounds themselves, mu/Gamma/Q(B) NOT established. -/

namespace EPeakMainStage2

theorem ratio_width :
    (738 : ℚ) / 665 - 3087 / 5184 = 196993 / 383040 := by
  norm_num

theorem rem_gt_half {rem main : ℚ} (hmain : 0 < main)
    (hlo : 3087 / 5184 ≤ rem / main) :
    main / 2 < rem := by
  have h := (le_div_iff₀ hmain).mp hlo
  linarith [h, hmain]

theorem theta_upper_numeric {main q : ℚ}
    (hmain : main ≤ 1) (hq : 0 ≤ q) :
    max (3 / 2 + main) (3 - 3 * q / 8 + 738 / 665 * main)
      ≤ 2733 / 665 := by
  apply max_le <;> linarith [hmain, hq]

theorem theta_lower_numeric {main q : ℚ}
    (hmain : 0 < main) (hq : q ≤ 8) :
    0 < 3 - 3 * q / 8 + 3087 / 5184 * main := by
  linarith [hmain, hq]

end EPeakMainStage2
